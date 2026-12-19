import 'dotenv/config';
import express, { type NextFunction, type Request, type Response } from 'express';
import fs from 'node:fs';
import path from 'node:path';
import {
  ALLOWED_IMAGE_MIMES,
  ALLOWED_VIDEO_MIMES,
  OWNER_PUBLIC_ID,
  UPLOADS_DIR,
  allocateNextPublicId,
  appendLog,
  clampRankLevel,
  clampRating1to10,
  computeNextRepeatDate,
  createId,
  createMediaToken,
  createSession,
  decryptBackupEnvelope,
  deleteSession,
  encryptJsonPayload,
  ensureDataDirs,
  getMondayKey,
  getMondayReminderState,
  getSession,
  hashSecret,
  isValidDataCategoryId,
  loadStore,
  makePeerThreadKey,
  normalizeLinkUrl,
  readAllUploadedMedia,
  refreshSessionNameForUser,
  replaceAllUploadedMedia,
  revokeSessionsForUser,
  safeTextEquals,
  sanitizeAvatarDataUrl,
  sanitizeChannelLinks,
  sanitizeHttpUrl,
  sanitizeSafeFileName,
  saveStore,
  stripAdminSecret,
  verifyMediaToken,
  verifySecret,
  type FullBackupPayload,
  type SessionRecord,
  type StoreData,
  type StoredAdminRecord,
} from './server/store';
import {
  countPassphraseWords,
  generate12WordPassphrase,
  normalizePassphrase,
} from './server/wordlist';
import {
  DATA_CATEGORY_MAP,
  type AdminBootstrapPayload,
  type AdminPublicProfile,
  type BalanceEntry,
  type ChannelStorageItem,
  type ChatMessage,
  type DataCategoryId,
  type DataVaultItem,
  type LinkRegistryRow,
  type OwnerBootstrapPayload,
  type PeerMessage,
  type PromotionRequest,
  type RankLevel,
  type TaskItem,
  type TaskRepeat,
} from './src/types';

const app = express();
const PORT = Number(process.env.PORT || 3000);

app.disable('x-powered-by');
app.set('trust proxy', 1);
app.use(express.json({ limit: '512kb' }));

// Baseline security headers
app.use((_req, res, next) => {
  res.setHeader('X-Content-Type-Options', 'nosniff');
  res.setHeader('Referrer-Policy', 'no-referrer');
  res.setHeader('Cache-Control', 'no-store');
  next();
});

// Load persistent store (auto-migrates existing data with IDs/ranks/totalEarned)
const store: StoreData = loadStore();

// Simple in-memory login rate limiter (per IP)
interface AttemptRecord {
  count: number;
  resetAt: number;
}
const loginAttempts = new Map<string, AttemptRecord>();
const LOGIN_WINDOW_MS = 1000 * 60 * 5;
const LOGIN_MAX_ATTEMPTS = 20;

function checkRateLimit(ip: string): boolean {
  const now = Date.now();
  const entry = loginAttempts.get(ip);
  if (!entry || now > entry.resetAt) {
    loginAttempts.set(ip, { count: 1, resetAt: now + LOGIN_WINDOW_MS });
    return true;
  }
  if (entry.count >= LOGIN_MAX_ATTEMPTS) return false;
  entry.count += 1;
  return true;
}

function clearRateLimit(ip: string): void {
  loginAttempts.delete(ip);
}

// SSE live event subscribers (strictly role-scoped notifications)
interface SseClient {
  id: string;
  session: SessionRecord;
  res: Response;
}
const sseClients = new Map<string, SseClient>();

function broadcastEvent(
  eventName: string,
  payload: Record<string, unknown>,
  targetAdminIds?: string | string[]
): void {
  const targets =
    targetAdminIds === undefined
      ? null
      : new Set(Array.isArray(targetAdminIds) ? targetAdminIds : [targetAdminIds]);

  const dataStr = `event: ${eventName}\ndata: ${JSON.stringify(payload)}\n\n`;
  for (const [id, client] of sseClients.entries()) {
    if (!getSession(client.session.token)) {
      try {
        client.res.end();
      } catch {
        // ignore
      }
      sseClients.delete(id);
      continue;
    }
    const shouldSend =
      client.session.role === 'owner' ||
      (targets !== null && targets.has(client.session.userId));
    if (!shouldSend) continue;
    try {
      client.res.write(dataStr);
    } catch {
      sseClients.delete(id);
    }
  }
}

function broadcastAllAdminsAndOwner(reason: string): void {
  const allIds = store.admins.map((a) => a.id);
  broadcastEvent('sync', { reason }, allIds);
}

function activateDueScheduledTasks(): boolean {
  const nowMs = Date.now();
  let changed = false;
  const activatedAdminIds = new Set<string>();

  for (const task of store.tasks) {
    if (task.status === 'scheduled' && task.scheduledFor) {
      const dueMs = new Date(task.scheduledFor).getTime();
      if (!Number.isNaN(dueMs) && dueMs <= nowMs) {
        task.status = 'active';
        task.deliveredAt = new Date().toISOString();
        changed = true;
        activatedAdminIds.add(task.adminId);
        const admin = store.admins.find((a) => a.id === task.adminId);
        const channel = store.channels.find((c) => c.id === task.channelId);
        appendLog(store, {
          actorRole: 'system',
          actorId: 'system',
          actorName: 'النظام',
          category: 'tasks',
          action: 'وصول مهمة مجدولة',
          details: `تم تسليم المهمة "${task.title}" في ${channel?.name ?? task.channelId} إلى ${admin?.name ?? 'أدمن'} (${admin?.publicId ?? ''})`,
        });
      }
    }
  }

  if (changed) {
    saveStore(store);
    broadcastEvent('sync', { reason: 'scheduled-task-delivered' }, Array.from(activatedAdminIds));
  }
  return changed;
}

setInterval(() => {
  activateDueScheduledTasks();
}, 20_000).unref();

function getEnvOwnerPassword(): string {
  return (process.env.OWNER_PASSWORD ?? '').trim();
}

function isOwnerConfigured(): boolean {
  return getEnvOwnerPassword().length > 0 || store.ownerCredential !== null;
}

function extractBearerToken(req: Request): string | undefined {
  const header = req.headers.authorization;
  if (!header || !header.startsWith('Bearer ')) return undefined;
  const token = header.slice(7).trim();
  return token || undefined;
}

interface AuthedRequest extends Request {
  session?: SessionRecord;
}

function requireAuth(req: AuthedRequest, res: Response, next: NextFunction): void {
  const token = extractBearerToken(req);
  const session = getSession(token);
  if (!session) {
    res.status(401).json({ error: 'جلسة غير صالحة أو منتهية. يرجى تسجيل الدخول مجدداً.' });
    return;
  }
  if (session.role === 'admin') {
    const admin = store.admins.find((a) => a.id === session.userId);
    if (!admin || !admin.active) {
      deleteSession(session.token);
      res.status(403).json({ error: 'تم إيقاف هذا الحساب من قبل المالك.' });
      return;
    }
  }
  req.session = session;
  next();
}

function requireOwner(req: AuthedRequest, res: Response, next: NextFunction): void {
  if (!req.session || req.session.role !== 'owner') {
    res.status(403).json({ error: 'هذا الإجراء مخصص للمالك فقط.' });
    return;
  }
  next();
}

function buildOwnerBootstrap(session: SessionRecord): OwnerBootstrapPayload {
  activateDueScheduledTasks();
  const storageCounts = new Map<string, number>();
  for (const item of store.storageItems) {
    storageCounts.set(item.channelId, (storageCounts.get(item.channelId) ?? 0) + 1);
  }
  return {
    user: {
      id: session.userId,
      publicId: OWNER_PUBLIC_ID,
      role: 'owner',
      name: 'المالك',
    },
    channels: store.channels.map((ch) => ({
      ...ch,
      storageCount: storageCounts.get(ch.id) ?? 0,
    })),
    storageItems: store.storageItems,
    linkRegistry: store.linkRegistry,
    dataVaultItems: store.dataVaultItems,
    dataShares: store.dataShares,
    admins: store.admins.map(stripAdminSecret),
    tasks: store.tasks,
    balanceEntries: store.balanceEntries,
    messages: store.messages,
    peerMessages: store.peerMessages,
    promotionRequests: store.promotionRequests,
    activityLogs: store.activityLogs,
    mondayReminder: getMondayReminderState(store),
    mediaToken: createMediaToken(session.userId, 'owner'),
    serverTime: new Date().toISOString(),
  };
}

/**
 * Strictly anonymized Admin bootstrap:
 * Other admins' real `name`, `roleNote`, `channelIds`, and live `balance` are
 * NEVER included — peers are only identified by their unique `publicId`.
 */
function buildAdminBootstrap(admin: StoredAdminRecord): AdminBootstrapPayload {
  activateDueScheduledTasks();
  const allowedIds = new Set(admin.channelIds);
  const channels = store.channels
    .filter((ch) => ch.visibleToAdmins && allowedIds.has(ch.id))
    .map((ch) => ({
      ...ch,
      storageCount: store.storageItems.filter((s) => s.channelId === ch.id).length,
    }));
  const visibleAllowedIds = new Set(channels.map((ch) => ch.id));

  const adminById = new Map(store.admins.map((a) => [a.id, a]));
  const completedCountByAdmin = new Map<string, number>();
  for (const t of store.tasks) {
    if (t.status === 'completed') {
      completedCountByAdmin.set(t.adminId, (completedCountByAdmin.get(t.adminId) ?? 0) + 1);
    }
  }

  const directory: AdminPublicProfile[] = store.admins
    .filter((a) => a.active || a.id === admin.id)
    .map((a) => ({
      id: a.id,
      publicId: a.publicId,
      rankLevel: a.rankLevel,
      bio: a.bio,
      avatarDataUrl: a.avatarDataUrl,
      active: a.active,
      totalEarned: a.totalEarned,
      currency: a.currency,
      completedTasksCount: completedCountByAdmin.get(a.id) ?? 0,
      isMe: a.id === admin.id,
    }))
    .sort((a, b) => {
      if (b.rankLevel !== a.rankLevel) return b.rankLevel - a.rankLevel;
      if (b.completedTasksCount !== a.completedTasksCount) {
        return b.completedTasksCount - a.completedTasksCount;
      }
      return b.totalEarned - a.totalEarned;
    });

  // Mask storage item author real names for other admins
  const maskedStorage: ChannelStorageItem[] = store.storageItems
    .filter((s) => visibleAllowedIds.has(s.channelId))
    .map((s) => {
      if (s.createdByRole === 'owner' || s.createdById === admin.id) return s;
      const author = adminById.get(s.createdById);
      return {
        ...s,
        createdByName: author?.publicId ?? 'أدمن',
      };
    });

  // Mask task sender labels (only 'المالك' or sender publicId)
  const myTasks: TaskItem[] = store.tasks
    .filter((t) => t.adminId === admin.id && t.status !== 'scheduled')
    .map((t) => {
      if (t.createdByRole === 'owner') return { ...t, createdByLabel: 'المالك' };
      const sender = adminById.get(t.createdById);
      return {
        ...t,
        createdByLabel: sender?.publicId ?? t.createdByLabel,
        createdByRank: sender?.rankLevel ?? t.createdByRank,
      };
    });

  // Tasks delegated BY this admin to lower-ranked admins (anonymized assignee)
  const delegatedTasks: TaskItem[] = store.tasks
    .filter((t) => t.createdByRole === 'admin' && t.createdById === admin.id)
    .map((t) => {
      const target = adminById.get(t.adminId);
      return {
        ...t,
        createdByLabel: admin.publicId,
        createdByRank: admin.rankLevel,
        assigneePublicId: target?.publicId ?? 'ID-?',
      };
    });

  const peerMessages: PeerMessage[] = store.peerMessages.filter(
    (m) => m.senderId === admin.id || m.recipientId === admin.id
  );

  // Determine which vault items this admin can access:
  // 1. Owned by one of admin's visible assigned channels
  // 2. Directly shared with one of admin's visible assigned channels
  // 3. Shared via category-level share into one of admin's visible assigned channels
  // 4. Explicitly attached (by item ID or category+channel) to one of admin's active/completed tasks
  const attachedItemIds = new Set<string>();
  const attachedChannelCats = new Set<string>();
  for (const t of myTasks) {
    for (const iid of t.attachedDataItemIds ?? []) attachedItemIds.add(iid);
    for (const cid of t.attachedDataCategories ?? []) {
      attachedChannelCats.add(`${t.channelId}:${cid}`);
    }
  }

  const categorySharedToMe = (item: DataVaultItem): boolean =>
    store.dataShares.some(
      (sh) =>
        sh.sourceChannelId === item.channelId &&
        sh.categoryId === item.categoryId &&
        sh.targetChannelIds.some((tid) => visibleAllowedIds.has(tid))
    );

  const visibleVaultItems: DataVaultItem[] = store.dataVaultItems
    .filter((item) => {
      if (visibleAllowedIds.has(item.channelId)) return true;
      if (item.sharedWithChannelIds.some((tid) => visibleAllowedIds.has(tid))) return true;
      if (categorySharedToMe(item)) return true;
      if (attachedItemIds.has(item.id)) return true;
      if (attachedChannelCats.has(`${item.channelId}:${item.categoryId}`)) return true;
      return false;
    })
    .map((item) => {
      if (item.createdByRole === 'owner' || item.createdById === admin.id) return item;
      const author = adminById.get(item.createdById);
      return {
        ...item,
        createdByName: author?.publicId ?? 'أدمن',
      };
    });

  return {
    user: {
      id: admin.id,
      publicId: admin.publicId,
      role: 'admin',
      name: admin.name,
      channelIds: admin.channelIds,
      canAddStorage: admin.canAddStorage,
      rankLevel: admin.rankLevel,
    },
    admin: stripAdminSecret(admin),
    channels,
    allChannelsPublic: store.channels
      .filter((c) => c.visibleToAdmins)
      .map((c) => ({
        id: c.id,
        number: c.number,
        name: c.name,
      })),
    storageItems: maskedStorage,
    dataVaultItems: visibleVaultItems,
    tasks: myTasks,
    delegatedTasks,
    balanceEntries: store.balanceEntries.filter((b) => b.adminId === admin.id),
    messages: store.messages.filter((m) => m.threadAdminId === admin.id),
    peerMessages,
    directory,
    promotionRequests: store.promotionRequests.filter((p) => p.adminId === admin.id),
    mediaToken: createMediaToken(admin.id, 'admin'),
    serverTime: new Date().toISOString(),
  };
}

function str(val: unknown, maxLen: number): string {
  if (typeof val !== 'string') return '';
  return val.trim().slice(0, maxLen);
}

// ============================================================================
// AUTH ROUTES
// ============================================================================

app.get('/api/auth/status', (_req, res) => {
  res.json({
    ownerConfigured: isOwnerConfigured(),
    envPasswordActive: getEnvOwnerPassword().length > 0,
  });
});

app.post('/api/auth/setup-owner', (req, res) => {
  const ip = req.ip || 'unknown';
  if (!checkRateLimit(ip)) {
    res.status(429).json({ error: 'تم تجاوز عدد المحاولات. حاول لاحقاً.' });
    return;
  }

  if (isOwnerConfigured()) {
    res.status(409).json({ error: 'تم إعداد كلمة سر المالك مسبقاً.' });
    return;
  }

  const password = typeof req.body?.password === 'string' ? req.body.password : '';
  if (password.length < 6 || password.length > 128) {
    res.status(400).json({ error: 'يجب أن تتكون كلمة سر المالك من 6 أحرف على الأقل.' });
    return;
  }

  const { salt, hash } = hashSecret(password);
  store.ownerCredential = {
    salt,
    hash,
    setAt: new Date().toISOString(),
  };
  appendLog(store, {
    actorRole: 'owner',
    actorId: 'owner',
    actorName: `المالك (${OWNER_PUBLIC_ID})`,
    category: 'auth',
    action: 'إعداد كلمة سر المالك',
    details: 'تم تأمين حساب المالك لأول مرة',
  });
  saveStore(store);

  const session = createSession('owner', 'owner', OWNER_PUBLIC_ID, 'المالك');
  clearRateLimit(ip);
  res.status(201).json({
    token: session.token,
    user: { id: 'owner', publicId: OWNER_PUBLIC_ID, role: 'owner', name: 'المالك' },
  });
});

app.post('/api/auth/login-owner', (req, res) => {
  const ip = req.ip || 'unknown';
  if (!checkRateLimit(ip)) {
    res.status(429).json({ error: 'محاولات كثيرة جداً. يرجى الانتظار قليلاً.' });
    return;
  }

  const password = typeof req.body?.password === 'string' ? req.body.password : '';
  if (!password) {
    res.status(400).json({ error: 'يرجى إدخال كلمة سر المالك.' });
    return;
  }

  const envPw = getEnvOwnerPassword();
  let ok = false;
  if (envPw.length > 0) {
    ok = safeTextEquals(password, envPw);
  } else if (store.ownerCredential) {
    ok = verifySecret(password, store.ownerCredential.salt, store.ownerCredential.hash);
  }

  if (!ok) {
    appendLog(store, {
      actorRole: 'system',
      actorId: 'unknown',
      actorName: 'محاولة دخول',
      category: 'auth',
      action: 'فشل دخول المالك',
      details: 'تم إدخال كلمة سر غير صحيحة لصفحة المالك',
    });
    saveStore(store);
    broadcastEvent('sync', { reason: 'auth-log' });
    res.status(401).json({ error: 'كلمة سر المالك غير صحيحة.' });
    return;
  }

  clearRateLimit(ip);
  appendLog(store, {
    actorRole: 'owner',
    actorId: 'owner',
    actorName: `المالك (${OWNER_PUBLIC_ID})`,
    category: 'auth',
    action: 'دخول المالك',
    details: 'تم تسجيل الدخول إلى صفحة المالك بنجاح',
  });
  saveStore(store);
  broadcastEvent('sync', { reason: 'owner-login' });

  const session = createSession('owner', 'owner', OWNER_PUBLIC_ID, 'المالك');
  res.json({
    token: session.token,
    user: { id: 'owner', publicId: OWNER_PUBLIC_ID, role: 'owner', name: 'المالك' },
  });
});

app.post('/api/auth/login-admin', (req, res) => {
  const ip = req.ip || 'unknown';
  if (!checkRateLimit(ip)) {
    res.status(429).json({ error: 'محاولات كثيرة جداً. يرجى الانتظار قليلاً.' });
    return;
  }

  const rawPassphrase = typeof req.body?.passphrase === 'string' ? req.body.passphrase : '';
  const normalized = normalizePassphrase(rawPassphrase);
  if (countPassphraseWords(normalized) !== 12) {
    res.status(400).json({ error: 'يرجى إدخال 12 كلمة كاملة مفصولة بمسافة.' });
    return;
  }

  const matched = store.admins.find((a) =>
    verifySecret(normalized, a.passphraseSalt, a.passphraseHash)
  );

  if (!matched) {
    appendLog(store, {
      actorRole: 'system',
      actorId: 'unknown',
      actorName: 'محاولة دخول',
      category: 'auth',
      action: 'فشل دخول أدمن',
      details: 'تمت محاولة الدخول بعبارة 12 كلمة غير مطابقة',
    });
    saveStore(store);
    broadcastEvent('sync', { reason: 'auth-log' });
    res.status(401).json({ error: 'كلمة السر المكونة من 12 كلمة غير صحيحة.' });
    return;
  }

  if (!matched.active) {
    appendLog(store, {
      actorRole: 'admin',
      actorId: matched.id,
      actorName: `${matched.name} (${matched.publicId})`,
      category: 'auth',
      action: 'محاولة دخول لحساب موقوف',
      details: `حاول "${matched.name}" (${matched.publicId}) الدخول لكن حسابه متوقف حالياً`,
    });
    saveStore(store);
    broadcastEvent('sync', { reason: 'auth-log' });
    res.status(403).json({ error: 'تم إيقاف هذا الحساب مؤقتاً من قبل المالك.' });
    return;
  }

  clearRateLimit(ip);
  matched.lastLoginAt = new Date().toISOString();
  appendLog(store, {
    actorRole: 'admin',
    actorId: matched.id,
    actorName: `${matched.name} (${matched.publicId})`,
    category: 'auth',
    action: 'دخول أدمن',
    details: `قام "${matched.name}" (${matched.publicId}) بتسجيل الدخول بنجاح`,
  });
  saveStore(store);
  broadcastEvent('sync', { reason: 'admin-login' });

  const session = createSession('admin', matched.id, matched.publicId, matched.name);
  res.json({
    token: session.token,
    user: {
      id: matched.id,
      publicId: matched.publicId,
      role: 'admin',
      name: matched.name,
      channelIds: matched.channelIds,
      canAddStorage: matched.canAddStorage,
      rankLevel: matched.rankLevel,
    },
  });
});

app.post('/api/auth/logout', requireAuth, (req: AuthedRequest, res) => {
  const session = req.session!;
  appendLog(store, {
    actorRole: session.role,
    actorId: session.userId,
    actorName: `${session.name} (${session.publicId})`,
    category: 'auth',
    action: session.role === 'owner' ? 'خروج المالك' : 'خروج أدمن',
    details: `قام "${session.name}" (${session.publicId}) بتسجيل الخروج`,
  });
  saveStore(store);
  deleteSession(session.token);
  broadcastEvent('sync', { reason: 'logout' });
  res.json({ ok: true });
});

// ============================================================================
// REAL-TIME SSE STREAM
// ============================================================================

app.get('/api/events', requireAuth, (req: AuthedRequest, res) => {
  const session = req.session!;
  res.setHeader('Content-Type', 'text/event-stream');
  res.setHeader('Cache-Control', 'no-cache, no-transform');
  res.setHeader('Connection', 'keep-alive');
  res.setHeader('X-Accel-Buffering', 'no');
  res.flushHeaders();

  const clientId = createId('sse');
  sseClients.set(clientId, { id: clientId, session, res });
  res.write(`event: ready\ndata: ${JSON.stringify({ ok: true })}\n\n`);

  const keepAlive = setInterval(() => {
    try {
      res.write(': ping\n\n');
    } catch {
      clearInterval(keepAlive);
      sseClients.delete(clientId);
    }
  }, 25_000);

  req.on('close', () => {
    clearInterval(keepAlive);
    sseClients.delete(clientId);
  });
});

// ============================================================================
// BOOTSTRAP & ACTIVITY TRACKING
// ============================================================================

app.get('/api/bootstrap', requireAuth, (req: AuthedRequest, res) => {
  const session = req.session!;
  if (session.role === 'owner') {
    res.json(buildOwnerBootstrap(session));
    return;
  }
  const admin = store.admins.find((a) => a.id === session.userId);
  if (!admin) {
    res.status(404).json({ error: 'الحساب غير موجود.' });
    return;
  }
  res.json(buildAdminBootstrap(admin));
});

app.post('/api/activity/track', requireAuth, (req: AuthedRequest, res) => {
  const session = req.session!;
  const action = str(req.body?.action, 120);
  const details = str(req.body?.details, 300);
  if (!action) {
    res.status(400).json({ error: 'إجراء غير صالح.' });
    return;
  }
  appendLog(store, {
    actorRole: session.role,
    actorId: session.userId,
    actorName: `${session.name} (${session.publicId})`,
    category: 'navigation',
    action,
    details: details || action,
  });
  saveStore(store);
  broadcastEvent('sync', { reason: 'activity' });
  res.json({ ok: true });
});

// ============================================================================
// OWNER: CHANNELS (INITIAL 10 + ADD MORE, LINKS, CATEGORY, VISIBILITY)
// ============================================================================

app.post('/api/owner/channels', requireAuth, requireOwner, (req: AuthedRequest, res) => {
  const name = str(req.body?.name, 80);
  const category = str(req.body?.category, 60);
  const description = str(req.body?.description, 400);
  const visibleToAdmins = req.body?.visibleToAdmins !== false;
  const { links, invalidCount } = sanitizeChannelLinks(req.body?.links);

  if (!name) {
    res.status(400).json({ error: 'يرجى إدخال اسم القناة الجديدة.' });
    return;
  }
  if (invalidCount > 0) {
    res.status(400).json({ error: 'يوجد رابط غير صالح. يرجى التأكد من الروابط (http أو https).' });
    return;
  }

  const maxNum = store.channels.reduce((m, c) => Math.max(m, c.number), 0);
  const num = maxNum + 1;
  const channel = {
    id: `ch-${createId('c')}`,
    number: num,
    name,
    category,
    description,
    visibleToAdmins,
    links,
    updatedAt: new Date().toISOString(),
  };
  store.channels.push(channel);

  appendLog(store, {
    actorRole: 'owner',
    actorId: 'owner',
    actorName: `المالك (${OWNER_PUBLIC_ID})`,
    category: 'channels',
    action: 'إضافة قناة جديدة',
    details: `تمت إضافة "${name}" (${category || 'بدون تصنيف'}) · الروابط: ${links.length} · ${
      visibleToAdmins ? 'ظاهرة للأدمن' : 'مخفية عن الأدمن'
    }`,
  });
  saveStore(store);
  broadcastAllAdminsAndOwner('channel-created');
  res.status(201).json({ channel });
});

app.patch('/api/owner/channels/:channelId', requireAuth, requireOwner, (req: AuthedRequest, res) => {
  const channel = store.channels.find((c) => c.id === req.params.channelId);
  if (!channel) {
    res.status(404).json({ error: 'القناة غير موجودة.' });
    return;
  }
  const name = typeof req.body?.name === 'string' ? str(req.body.name, 80) : channel.name;
  const category =
    typeof req.body?.category === 'string' ? str(req.body.category, 60) : channel.category;
  const description =
    typeof req.body?.description === 'string' ? str(req.body.description, 400) : channel.description;
  const visibleToAdmins =
    typeof req.body?.visibleToAdmins === 'boolean'
      ? req.body.visibleToAdmins
      : channel.visibleToAdmins;

  if (!name) {
    res.status(400).json({ error: 'يرجى إدخال اسم صالح للقناة.' });
    return;
  }

  const changes: string[] = [];
  if (name !== channel.name) changes.push(`الاسم إلى "${name}"`);
  if (category !== channel.category) changes.push(`التصنيف إلى "${category || 'بدون تصنيف'}"`);
  if (description !== channel.description) changes.push('الوصف');
  if (visibleToAdmins !== channel.visibleToAdmins) {
    changes.push(visibleToAdmins ? 'التصريح بالظهور للأدمن' : 'إخفاء القناة عن الأدمن');
  }

  if (req.body?.links !== undefined) {
    const { links, invalidCount } = sanitizeChannelLinks(req.body.links);
    if (invalidCount > 0) {
      res
        .status(400)
        .json({ error: 'يوجد رابط غير صالح. تأكد من إدخال روابط ويب صحيحة (مثل https://...).' });
      return;
    }
    channel.links = links;
    changes.push(`الروابط (${links.length})`);
  }

  channel.name = name;
  channel.category = category;
  channel.description = description;
  channel.visibleToAdmins = visibleToAdmins;
  channel.updatedAt = new Date().toISOString();

  appendLog(store, {
    actorRole: 'owner',
    actorId: 'owner',
    actorName: `المالك (${OWNER_PUBLIC_ID})`,
    category: 'channels',
    action: 'تحديث بيانات قناة',
    details: `قناة رقم ${channel.number} ("${name}"): ${changes.join(' · ') || 'تحديث'}`,
  });
  saveStore(store);
  broadcastAllAdminsAndOwner('channel-updated');
  res.json({ channel });
});

app.delete('/api/owner/channels/:channelId', requireAuth, requireOwner, (req: AuthedRequest, res) => {
  if (store.channels.length <= 1) {
    res.status(400).json({ error: 'لا يمكن حذف آخر قناة في الموقع.' });
    return;
  }
  const idx = store.channels.findIndex((c) => c.id === req.params.channelId);
  if (idx === -1) {
    res.status(404).json({ error: 'القناة غير موجودة.' });
    return;
  }
  const [removed] = store.channels.splice(idx, 1);
  store.storageItems = store.storageItems.filter((s) => s.channelId !== removed.id);
  store.dataVaultItems = store.dataVaultItems.filter((v) => v.channelId !== removed.id);
  for (const v of store.dataVaultItems) {
    v.sharedWithChannelIds = v.sharedWithChannelIds.filter((id) => id !== removed.id);
  }
  store.dataShares = store.dataShares.filter((sh) => sh.sourceChannelId !== removed.id);
  for (const sh of store.dataShares) {
    sh.targetChannelIds = sh.targetChannelIds.filter((id) => id !== removed.id);
  }
  for (const admin of store.admins) {
    admin.channelIds = admin.channelIds.filter((id) => id !== removed.id);
  }
  appendLog(store, {
    actorRole: 'owner',
    actorId: 'owner',
    actorName: `المالك (${OWNER_PUBLIC_ID})`,
    category: 'channels',
    action: 'حذف قناة',
    details: `تم حذف القناة "${removed.name}"`,
  });
  saveStore(store);
  broadcastAllAdminsAndOwner('channel-deleted');
  res.json({ ok: true });
});

// ============================================================================
// CHANNELS STORAGE (OWNER + AUTHORIZED ADMINS)
// ============================================================================

app.post('/api/channels/:channelId/storage', requireAuth, (req: AuthedRequest, res) => {
  const session = req.session!;
  const channel = store.channels.find((c) => c.id === req.params.channelId);
  if (!channel) {
    res.status(404).json({ error: 'القناة غير موجودة.' });
    return;
  }

  if (session.role === 'admin') {
    const admin = store.admins.find((a) => a.id === session.userId);
    if (
      !admin ||
      !channel.visibleToAdmins ||
      !admin.channelIds.includes(channel.id) ||
      !admin.canAddStorage
    ) {
      res.status(403).json({ error: 'ليست لديك صلاحية الإضافة في تخزين هذه القناة.' });
      return;
    }
  }

  const title = str(req.body?.title, 140);
  const content = str(req.body?.content, 4000);
  if (!title) {
    res.status(400).json({ error: 'يرجى إدخال عنوان للملف أو الملاحظة.' });
    return;
  }

  const now = new Date().toISOString();
  const item: ChannelStorageItem = {
    id: createId('itm'),
    channelId: channel.id,
    title,
    content,
    createdByRole: session.role,
    createdById: session.userId,
    createdByName: session.role === 'owner' ? 'المالك' : session.name,
    createdAt: now,
    updatedAt: now,
  };
  store.storageItems.unshift(item);

  appendLog(store, {
    actorRole: session.role,
    actorId: session.userId,
    actorName: `${session.name} (${session.publicId})`,
    category: 'channels',
    action: 'إضافة عنصر في تخزين القناة',
    details: `تم حفظ "${title}" داخل "${channel.name}"`,
  });
  saveStore(store);

  const authorizedIds = store.admins
    .filter((a) => a.channelIds.includes(channel.id))
    .map((a) => a.id);
  broadcastEvent('sync', { reason: 'storage-added' }, authorizedIds);
  res.status(201).json({ item });
});

app.patch('/api/channels/:channelId/storage/:itemId', requireAuth, (req: AuthedRequest, res) => {
  const session = req.session!;
  const item = store.storageItems.find(
    (s) => s.id === req.params.itemId && s.channelId === req.params.channelId
  );
  if (!item) {
    res.status(404).json({ error: 'العنصر غير موجود.' });
    return;
  }
  if (session.role === 'admin' && item.createdById !== session.userId) {
    res.status(403).json({ error: 'يمكنك فقط تعديل العناصر التي أضفتها.' });
    return;
  }
  const title = str(req.body?.title, 140);
  const content = str(req.body?.content, 4000);
  if (!title) {
    res.status(400).json({ error: 'يرجى إدخال عنوان صالح.' });
    return;
  }
  item.title = title;
  item.content = content;
  item.updatedAt = new Date().toISOString();

  const channel = store.channels.find((c) => c.id === item.channelId);
  appendLog(store, {
    actorRole: session.role,
    actorId: session.userId,
    actorName: `${session.name} (${session.publicId})`,
    category: 'channels',
    action: 'تعديل عنصر تخزين',
    details: `تم تعديل "${title}" في "${channel?.name ?? item.channelId}"`,
  });
  saveStore(store);

  const authorizedIds = store.admins
    .filter((a) => a.channelIds.includes(item.channelId))
    .map((a) => a.id);
  broadcastEvent('sync', { reason: 'storage-updated' }, authorizedIds);
  res.json({ item });
});

app.delete('/api/channels/:channelId/storage/:itemId', requireAuth, (req: AuthedRequest, res) => {
  const session = req.session!;
  const idx = store.storageItems.findIndex(
    (s) => s.id === req.params.itemId && s.channelId === req.params.channelId
  );
  if (idx === -1) {
    res.status(404).json({ error: 'العنصر غير موجود.' });
    return;
  }
  const item = store.storageItems[idx];
  if (session.role === 'admin' && item.createdById !== session.userId) {
    res.status(403).json({ error: 'لا يمكنك حذف عنصر لم تقم بإضافته.' });
    return;
  }
  store.storageItems.splice(idx, 1);

  const channel = store.channels.find((c) => c.id === item.channelId);
  appendLog(store, {
    actorRole: session.role,
    actorId: session.userId,
    actorName: `${session.name} (${session.publicId})`,
    category: 'channels',
    action: 'حذف عنصر تخزين',
    details: `تم حذف "${item.title}" من "${channel?.name ?? item.channelId}"`,
  });
  saveStore(store);

  const authorizedIds = store.admins
    .filter((a) => a.channelIds.includes(item.channelId))
    .map((a) => a.id);
  broadcastEvent('sync', { reason: 'storage-deleted' }, authorizedIds);
  res.json({ ok: true });
});

// ============================================================================
// OWNER: ADMIN ACCOUNTS (12-WORD PASSPHRASE + AUTO ID + 5-STAR RANK)
// ============================================================================

app.post('/api/owner/admins', requireAuth, requireOwner, (req: AuthedRequest, res) => {
  const name = str(req.body?.name, 80);
  const roleNote = str(req.body?.roleNote, 200);
  const rankLevel: RankLevel = clampRankLevel(req.body?.rankLevel ?? 1);
  const rawChannelIds = Array.isArray(req.body?.channelIds) ? req.body.channelIds : [];
  const validChannelIds = new Set(store.channels.map((c) => c.id));
  const channelIds: string[] = Array.from(
    new Set<string>(
      rawChannelIds.filter(
        (id: unknown): id is string => typeof id === 'string' && validChannelIds.has(id)
      )
    )
  );
  const canAddStorage = Boolean(req.body?.canAddStorage);
  const currency = str(req.body?.currency, 10) || '$';

  if (!name) {
    res.status(400).json({ error: 'يرجى إدخال اسم حساب الأدمن.' });
    return;
  }

  let oneTimePassphrase = generate12WordPassphrase();
  let attempts = 0;
  while (
    store.admins.some((a) => verifySecret(oneTimePassphrase, a.passphraseSalt, a.passphraseHash)) &&
    attempts < 5
  ) {
    oneTimePassphrase = generate12WordPassphrase();
    attempts += 1;
  }

  const { salt, hash } = hashSecret(normalizePassphrase(oneTimePassphrase));
  const publicId = allocateNextPublicId(store);
  const now = new Date().toISOString();

  const record: StoredAdminRecord = {
    id: createId('adm'),
    publicId,
    name,
    roleNote,
    bio: '',
    avatarDataUrl: null,
    rankLevel,
    channelIds,
    canAddStorage,
    active: true,
    balance: 0,
    totalEarned: 0,
    currency,
    lastBalanceUpdate: null,
    lastLoginAt: null,
    createdAt: now,
    passphraseUpdatedAt: now,
    passphraseSalt: salt,
    passphraseHash: hash,
  };
  store.admins.push(record);

  const channelNames = store.channels
    .filter((c) => channelIds.includes(c.id))
    .map((c) => c.name)
    .join('، ');

  appendLog(store, {
    actorRole: 'owner',
    actorId: 'owner',
    actorName: `المالك (${OWNER_PUBLIC_ID})`,
    category: 'accounts',
    action: 'إنشاء حساب أدمن جديد',
    details: `تم إنشاء "${name}" بالمعرّف ${publicId} ورتبة ${rankLevel} نجمة. القنوات: ${channelNames || 'بدون قنوات'}`,
  });
  saveStore(store);

  broadcastAllAdminsAndOwner('admin-created');
  res.status(201).json({
    admin: stripAdminSecret(record),
    oneTimePassphrase,
  });
});

app.patch('/api/owner/admins/:adminId', requireAuth, requireOwner, (req: AuthedRequest, res) => {
  const admin = store.admins.find((a) => a.id === req.params.adminId);
  if (!admin) {
    res.status(404).json({ error: 'حساب الأدمن غير موجود.' });
    return;
  }

  const changes: string[] = [];
  if (typeof req.body?.name === 'string') {
    const nextName = str(req.body.name, 80);
    if (!nextName) {
      res.status(400).json({ error: 'اسم الأدمن لا يمكن أن يكون فارغاً.' });
      return;
    }
    if (nextName !== admin.name) {
      changes.push(`الاسم إلى "${nextName}"`);
      admin.name = nextName;
      refreshSessionNameForUser(admin.id, nextName);
    }
  }
  if (typeof req.body?.roleNote === 'string') {
    admin.roleNote = str(req.body.roleNote, 200);
    changes.push('الملاحظة');
  }
  if (req.body?.rankLevel !== undefined) {
    const nextRank = clampRankLevel(req.body.rankLevel);
    if (nextRank !== admin.rankLevel) {
      changes.push(`الرتبة من ${admin.rankLevel} إلى ${nextRank} نجوم`);
      admin.rankLevel = nextRank;
    }
  }
  if (Array.isArray(req.body?.channelIds)) {
    const valid = new Set(store.channels.map((c) => c.id));
    admin.channelIds = Array.from(
      new Set<string>(
        req.body.channelIds.filter(
          (id: unknown): id is string => typeof id === 'string' && valid.has(id)
        )
      )
    );
    changes.push(`القنوات (${admin.channelIds.length})`);
  }
  if (typeof req.body?.canAddStorage === 'boolean') {
    admin.canAddStorage = req.body.canAddStorage;
    changes.push(admin.canAddStorage ? 'تفعيل الإضافة في التخزين' : 'إلغاء الإضافة في التخزين');
  }
  if (typeof req.body?.active === 'boolean' && req.body.active !== admin.active) {
    admin.active = req.body.active;
    if (!admin.active) {
      revokeSessionsForUser(admin.id);
      changes.push('إيقاف الحساب فوراً');
    } else {
      changes.push('إعادة تفعيل الحساب');
    }
  }

  appendLog(store, {
    actorRole: 'owner',
    actorId: 'owner',
    actorName: `المالك (${OWNER_PUBLIC_ID})`,
    category: req.body?.rankLevel !== undefined && changes.some((c) => c.includes('الرتبة'))
      ? 'ranks'
      : 'accounts',
    action: 'تحديث بيانات أدمن',
    details: `حساب "${admin.name}" (${admin.publicId}): ${changes.join(' · ') || 'تحديث الصلاحيات'}`,
  });
  saveStore(store);

  broadcastAllAdminsAndOwner('admin-updated');
  res.json({ admin: stripAdminSecret(admin) });
});

app.post(
  '/api/owner/admins/:adminId/reset-passphrase',
  requireAuth,
  requireOwner,
  (req: AuthedRequest, res) => {
    const admin = store.admins.find((a) => a.id === req.params.adminId);
    if (!admin) {
      res.status(404).json({ error: 'حساب الأدمن غير موجود.' });
      return;
    }

    const oneTimePassphrase = generate12WordPassphrase();
    const { salt, hash } = hashSecret(normalizePassphrase(oneTimePassphrase));
    admin.passphraseSalt = salt;
    admin.passphraseHash = hash;
    admin.passphraseUpdatedAt = new Date().toISOString();
    revokeSessionsForUser(admin.id);

    appendLog(store, {
      actorRole: 'owner',
      actorId: 'owner',
      actorName: `المالك (${OWNER_PUBLIC_ID})`,
      category: 'accounts',
      action: 'إعادة توليد 12 كلمة سر',
      details: `تم إصدار 12 كلمة جديدة لحساب "${admin.name}" (${admin.publicId}) وإلغاء الجلسات السابقة`,
    });
    saveStore(store);

    broadcastEvent('sync', { reason: 'passphrase-reset' });
    res.json({ admin: stripAdminSecret(admin), oneTimePassphrase });
  }
);

app.delete('/api/owner/admins/:adminId', requireAuth, requireOwner, (req: AuthedRequest, res) => {
  const idx = store.admins.findIndex((a) => a.id === req.params.adminId);
  if (idx === -1) {
    res.status(404).json({ error: 'حساب الأدمن غير موجود.' });
    return;
  }
  const [removed] = store.admins.splice(idx, 1);
  revokeSessionsForUser(removed.id);
  store.tasks = store.tasks.filter((t) => t.adminId !== removed.id);
  store.messages = store.messages.filter((m) => m.threadAdminId !== removed.id);
  store.peerMessages = store.peerMessages.filter(
    (m) => m.senderId !== removed.id && m.recipientId !== removed.id
  );
  store.promotionRequests = store.promotionRequests.filter((p) => p.adminId !== removed.id);

  appendLog(store, {
    actorRole: 'owner',
    actorId: 'owner',
    actorName: `المالك (${OWNER_PUBLIC_ID})`,
    category: 'accounts',
    action: 'حذف حساب أدمن',
    details: `تم حذف حساب "${removed.name}" (${removed.publicId})`,
  });
  saveStore(store);

  broadcastAllAdminsAndOwner('admin-deleted');
  res.json({ ok: true });
});

// ============================================================================
// ADMIN SELF-PROFILE (AVATAR + BIO)
// ============================================================================

app.patch('/api/admin/profile', requireAuth, (req: AuthedRequest, res) => {
  const session = req.session!;
  if (session.role !== 'admin') {
    res.status(403).json({ error: 'مخصص لحسابات الأدمن فقط.' });
    return;
  }
  const admin = store.admins.find((a) => a.id === session.userId);
  if (!admin) {
    res.status(404).json({ error: 'الحساب غير موجود.' });
    return;
  }

  const changes: string[] = [];
  if (typeof req.body?.bio === 'string') {
    const bio = str(req.body.bio, 500);
    if (bio !== admin.bio) {
      admin.bio = bio;
      changes.push('تحديث وصف البروفيل');
    }
  }

  if (req.body?.avatarDataUrl !== undefined) {
    if (req.body.avatarDataUrl === null || req.body.avatarDataUrl === '') {
      admin.avatarDataUrl = null;
      changes.push('إزالة الصورة الشخصية');
    } else {
      const sanitized = sanitizeAvatarDataUrl(req.body.avatarDataUrl);
      if (!sanitized) {
        res.status(400).json({
          error: 'صيغة الصورة غير مدعومة أو حجمها كبير جداً. استخدم صورة PNG أو JPG أو WebP.',
        });
        return;
      }
      admin.avatarDataUrl = sanitized;
      changes.push('تحديث الصورة الشخصية');
    }
  }

  if (changes.length > 0) {
    appendLog(store, {
      actorRole: 'admin',
      actorId: admin.id,
      actorName: `${admin.name} (${admin.publicId})`,
      category: 'ranks',
      action: 'تحديث الملف الشخصي',
      details: `${admin.name} (${admin.publicId}): ${changes.join(' · ')}`,
    });
    saveStore(store);
    broadcastAllAdminsAndOwner('profile-updated');
  }

  res.json({ admin: stripAdminSecret(admin) });
});

// ============================================================================
// OWNER: BALANCES, CUMULATIVE TOTAL EARNED & MONDAY REMINDER
// ============================================================================

app.post(
  '/api/owner/admins/:adminId/balance',
  requireAuth,
  requireOwner,
  (req: AuthedRequest, res) => {
    const admin = store.admins.find((a) => a.id === req.params.adminId);
    if (!admin) {
      res.status(404).json({ error: 'حساب الأدمن غير موجود.' });
      return;
    }
    const amount = Number(req.body?.amount);
    const kind =
      req.body?.kind === 'add' || req.body?.kind === 'subtract' ? req.body.kind : 'set';
    const note = str(req.body?.note, 300);
    const currency = str(req.body?.currency, 10) || admin.currency || '$';
    const markMondayConfirmed = Boolean(req.body?.markMondayConfirmed);

    if (!Number.isFinite(amount) || amount < 0 || amount > 100_000_000_000) {
      res.status(400).json({ error: 'يرجى إدخال مبلغ مالي صحيح.' });
      return;
    }

    const roundedAmount = Math.round(amount * 100) / 100;
    const prev = admin.balance;
    const currencyChanged = currency !== admin.currency;
    let next = prev;
    let earnedDelta = 0;

    if (kind === 'set') {
      next = roundedAmount;
      if (!currencyChanged && next > prev) {
        earnedDelta = Math.round((next - prev) * 100) / 100;
      } else if (currencyChanged && prev === 0) {
        earnedDelta = next;
      }
    } else if (kind === 'add') {
      next = Math.round((prev + roundedAmount) * 100) / 100;
      earnedDelta = roundedAmount;
    } else if (kind === 'subtract') {
      next = Math.max(0, Math.round((prev - roundedAmount) * 100) / 100);
    }

    admin.balance = next;
    if (earnedDelta > 0) {
      admin.totalEarned = Math.round(((admin.totalEarned || 0) + earnedDelta) * 100) / 100;
    }
    admin.currency = currency;
    const now = new Date().toISOString();
    admin.lastBalanceUpdate = now;

    const mondayState = getMondayKey();
    const isMondayUpdate = markMondayConfirmed || mondayState.isMondayToday;
    if (isMondayUpdate) {
      store.lastConfirmedMondayKey = mondayState.currentMondayKey;
    }

    const entry: BalanceEntry = {
      id: createId('bal'),
      adminId: admin.id,
      amount: roundedAmount,
      previousBalance: prev,
      newBalance: next,
      earnedDelta,
      currency,
      note,
      kind,
      isMondayUpdate,
      createdAt: now,
    };
    store.balanceEntries.unshift(entry);

    const kindLabel =
      kind === 'set' ? 'تحديد الرصيد' : kind === 'add' ? 'إضافة مبلغ' : 'خصم مبلغ';
    const currencyLabel = currency.toUpperCase() === 'DZD' ? 'د.ج' : currency;
    appendLog(store, {
      actorRole: 'owner',
      actorId: 'owner',
      actorName: `المالك (${OWNER_PUBLIC_ID})`,
      category: 'balances',
      action: `تحديث أموال (${kindLabel})`,
      details: `${admin.name} (${admin.publicId}): ${prev} → ${next} ${currencyLabel} · إجمالي المكتسب: ${admin.totalEarned} ${currencyLabel}${note ? ` — ${note}` : ''}`,
    });
    saveStore(store);

    broadcastAllAdminsAndOwner('balance-updated');
    res.json({
      admin: stripAdminSecret(admin),
      entry,
      mondayReminder: getMondayReminderState(store),
    });
  }
);

app.post('/api/owner/monday/confirm', requireAuth, requireOwner, (_req: AuthedRequest, res) => {
  const { currentMondayKey } = getMondayKey();
  store.lastConfirmedMondayKey = currentMondayKey;
  appendLog(store, {
    actorRole: 'owner',
    actorId: 'owner',
    actorName: `المالك (${OWNER_PUBLIC_ID})`,
    category: 'balances',
    action: 'تأكيد مراجعة أموال يوم الاثنين',
    details: `تم تأكيد مراجعة وتحديث أرصدة يوم الاثنين (${currentMondayKey})`,
  });
  saveStore(store);
  broadcastEvent('sync', { reason: 'monday-confirmed' });
  res.json({ mondayReminder: getMondayReminderState(store) });
});

// ============================================================================
// TASKS & SCHEDULING (OWNER + HIGHER-RANK -> LOWER-RANK DELEGATION)
// ============================================================================

app.post('/api/owner/tasks', requireAuth, requireOwner, (req: AuthedRequest, res) => {
  const channelId = str(req.body?.channelId, 40);
  const adminId = str(req.body?.adminId, 40);
  const title = str(req.body?.title, 180);
  const details = str(req.body?.details, 2000);
  const scheduleMode = str(req.body?.scheduleMode, 20) || 'now';
  const customDateTime = typeof req.body?.scheduledFor === 'string' ? req.body.scheduledFor : '';
  const repeatRaw = str(req.body?.repeat, 20);
  const repeat: TaskRepeat =
    repeatRaw === 'daily' || repeatRaw === 'weekly' || repeatRaw === 'monthly'
      ? repeatRaw
      : 'none';

  const channel = store.channels.find((c) => c.id === channelId);
  const admin = store.admins.find((a) => a.id === adminId);
  if (!channel) {
    res.status(400).json({ error: 'يرجى اختيار قناة صحيحة.' });
    return;
  }
  if (!admin) {
    res.status(400).json({ error: 'يرجى اختيار حساب أدمن صحيح.' });
    return;
  }
  if (!title) {
    res.status(400).json({ error: 'يرجى كتابة عنوان المهمة.' });
    return;
  }

  const now = new Date();
  let scheduledFor: string | null = null;
  let status: TaskItem['status'] = 'active';
  let deliveredAt: string | null = now.toISOString();

  if (scheduleMode === 'tomorrow') {
    const dt = new Date(now.getTime());
    dt.setDate(dt.getDate() + 1);
    scheduledFor = dt.toISOString();
    status = 'scheduled';
    deliveredAt = null;
  } else if (scheduleMode === 'month') {
    const dt = new Date(now.getTime());
    dt.setMonth(dt.getMonth() + 1);
    scheduledFor = dt.toISOString();
    status = 'scheduled';
    deliveredAt = null;
  } else if (scheduleMode === 'custom') {
    const parsed = new Date(customDateTime);
    if (Number.isNaN(parsed.getTime())) {
      res.status(400).json({ error: 'يرجى اختيار تاريخ ووقت جدولة صالح.' });
      return;
    }
    if (parsed.getTime() > now.getTime() + 10_000) {
      scheduledFor = parsed.toISOString();
      status = 'scheduled';
      deliveredAt = null;
    } else {
      scheduledFor = parsed.toISOString();
      status = 'active';
      deliveredAt = now.toISOString();
    }
  }

  const attachedDataCategories: DataCategoryId[] = Array.isArray(req.body?.attachedDataCategories)
    ? Array.from(
        new Set<DataCategoryId>(
          req.body.attachedDataCategories.filter((c: unknown): c is DataCategoryId =>
            isValidDataCategoryId(c)
          )
        )
      )
    : [];
  const validItemIds = new Set(store.dataVaultItems.map((i) => i.id));
  const attachedDataItemIds: string[] = Array.isArray(req.body?.attachedDataItemIds)
    ? Array.from(
        new Set<string>(
          req.body.attachedDataItemIds.filter(
            (id: unknown): id is string => typeof id === 'string' && validItemIds.has(id)
          )
        )
      )
    : [];

  const task: TaskItem = {
    id: createId('tsk'),
    channelId: channel.id,
    adminId: admin.id,
    createdByRole: 'owner',
    createdById: 'owner',
    createdByLabel: 'المالك',
    title,
    details,
    attachedDataCategories,
    attachedDataItemIds,
    status,
    scheduledFor,
    repeat,
    createdAt: now.toISOString(),
    deliveredAt,
    completedAt: null,
    completionNote: '',
  };
  store.tasks.unshift(task);

  appendLog(store, {
    actorRole: 'owner',
    actorId: 'owner',
    actorName: `المالك (${OWNER_PUBLIC_ID})`,
    category: 'tasks',
    action: status === 'scheduled' ? 'جدولة مهمة جديدة' : 'إرسال مهمة جديدة',
    details: `المهمة "${title}" إلى "${admin.name}" (${admin.publicId}) ضمن "${channel.name}"${
      status === 'scheduled' && scheduledFor
        ? ` (موعد الإرسال: ${scheduledFor.slice(0, 16).replace('T', ' ')})`
        : ''
    }`,
  });
  saveStore(store);

  broadcastEvent('sync', { reason: 'task-created' }, status === 'active' ? admin.id : undefined);
  res.status(201).json({ task });
});

/**
 * Higher-ranked Admin assigns a task directly to a strictly lower-ranked Admin.
 */
app.post('/api/admin/tasks/delegate', requireAuth, (req: AuthedRequest, res) => {
  const session = req.session!;
  if (session.role !== 'admin') {
    res.status(403).json({ error: 'استخدم لوحة المالك لإرسال المهام.' });
    return;
  }
  const sender = store.admins.find((a) => a.id === session.userId);
  if (!sender || !sender.active) {
    res.status(403).json({ error: 'الحساب غير نشط.' });
    return;
  }
  const targetId = str(req.body?.targetAdminId, 40);
  const channelId = str(req.body?.channelId, 40);
  const title = str(req.body?.title, 180);
  const details = str(req.body?.details, 2000);

  const target = store.admins.find((a) => a.id === targetId && a.active);
  if (!target) {
    res.status(404).json({ error: 'الحساب المستهدف غير موجود أو متوقف.' });
    return;
  }
  if (target.id === sender.id || sender.rankLevel <= target.rankLevel) {
    res.status(403).json({
      error: 'يمكنك إرسال المهام فقط للأعضاء ذوي رتبة أقل من رتبتك العسكرية.',
    });
    return;
  }
  const channel = store.channels.find((c) => c.id === channelId) ?? store.channels[0];
  if (!title) {
    res.status(400).json({ error: 'يرجى كتابة عنوان المهمة.' });
    return;
  }

  const attachedDataCategories: DataCategoryId[] = Array.isArray(req.body?.attachedDataCategories)
    ? Array.from(
        new Set<DataCategoryId>(
          req.body.attachedDataCategories.filter((c: unknown): c is DataCategoryId =>
            isValidDataCategoryId(c)
          )
        )
      )
    : [];

  const now = new Date().toISOString();
  const task: TaskItem = {
    id: createId('tsk'),
    channelId: channel.id,
    adminId: target.id,
    createdByRole: 'admin',
    createdById: sender.id,
    createdByLabel: sender.publicId,
    createdByRank: sender.rankLevel,
    title,
    details,
    attachedDataCategories,
    attachedDataItemIds: [],
    status: 'active',
    scheduledFor: null,
    repeat: 'none',
    createdAt: now,
    deliveredAt: now,
    completedAt: null,
    completionNote: '',
  };
  store.tasks.unshift(task);

  appendLog(store, {
    actorRole: 'admin',
    actorId: sender.id,
    actorName: `${sender.name} (${sender.publicId})`,
    category: 'tasks',
    action: 'إرسال مهمة من رتبة أعلى',
    details: `أرسل "${sender.name}" (${sender.publicId} — ${sender.rankLevel}★) مهمة "${title}" إلى "${target.name}" (${target.publicId} — ${target.rankLevel}★) في "${channel.name}"`,
  });
  saveStore(store);

  broadcastEvent('sync', { reason: 'peer-task-created' }, [sender.id, target.id]);
  res.status(201).json({
    task: { ...task, assigneePublicId: target.publicId },
  });
});

app.post('/api/owner/tasks/:taskId/push-now', requireAuth, requireOwner, (req: AuthedRequest, res) => {
  const task = store.tasks.find((t) => t.id === req.params.taskId);
  if (!task) {
    res.status(404).json({ error: 'المهمة غير موجودة.' });
    return;
  }
  if (task.status !== 'scheduled') {
    res.status(400).json({ error: 'المهمة مرسلة مسبقاً.' });
    return;
  }
  task.status = 'active';
  task.deliveredAt = new Date().toISOString();

  const admin = store.admins.find((a) => a.id === task.adminId);
  const channel = store.channels.find((c) => c.id === task.channelId);
  appendLog(store, {
    actorRole: 'owner',
    actorId: 'owner',
    actorName: `المالك (${OWNER_PUBLIC_ID})`,
    category: 'tasks',
    action: 'إرسال مهمة مجدولة فوراً',
    details: `تم إرسال "${task.title}" في "${channel?.name ?? task.channelId}" إلى "${admin?.name ?? ''}" (${admin?.publicId ?? ''}) الآن`,
  });
  saveStore(store);

  broadcastEvent('sync', { reason: 'task-pushed' }, task.adminId);
  res.json({ task });
});

app.delete('/api/owner/tasks/:taskId', requireAuth, requireOwner, (req: AuthedRequest, res) => {
  const idx = store.tasks.findIndex((t) => t.id === req.params.taskId);
  if (idx === -1) {
    res.status(404).json({ error: 'المهمة غير موجودة.' });
    return;
  }
  const [removed] = store.tasks.splice(idx, 1);
  const admin = store.admins.find((a) => a.id === removed.adminId);
  appendLog(store, {
    actorRole: 'owner',
    actorId: 'owner',
    actorName: `المالك (${OWNER_PUBLIC_ID})`,
    category: 'tasks',
    action: 'حذف مهمة',
    details: `تم حذف المهمة "${removed.title}" الخاصة بـ "${admin?.name ?? ''}" (${admin?.publicId ?? ''})`,
  });
  saveStore(store);

  const targets =
    removed.createdByRole === 'admin'
      ? [removed.adminId, removed.createdById]
      : [removed.adminId];
  broadcastEvent('sync', { reason: 'task-deleted' }, targets);
  res.json({ ok: true });
});

app.post('/api/tasks/:taskId/complete', requireAuth, (req: AuthedRequest, res) => {
  const session = req.session!;
  const task = store.tasks.find((t) => t.id === req.params.taskId);
  if (!task) {
    res.status(404).json({ error: 'المهمة غير موجودة.' });
    return;
  }
  if (session.role === 'admin' && task.adminId !== session.userId) {
    res.status(403).json({ error: 'لا يمكنك تعديل مهمة غير مخصصة لك.' });
    return;
  }
  if (task.status !== 'active') {
    res.status(400).json({ error: 'هذه المهمة ليست قيد التنفيذ حالياً.' });
    return;
  }

  const completionNote = str(req.body?.completionNote, 1000);
  task.status = 'completed';
  task.completedAt = new Date().toISOString();
  task.completionNote = completionNote;

  let nextTask: TaskItem | null = null;
  if (task.repeat !== 'none') {
    const nextDate = computeNextRepeatDate(task.scheduledFor || task.completedAt, task.repeat);
    if (nextDate) {
      nextTask = {
        id: createId('tsk'),
        channelId: task.channelId,
        adminId: task.adminId,
        createdByRole: task.createdByRole,
        createdById: task.createdById,
        createdByLabel: task.createdByLabel,
        createdByRank: task.createdByRank,
        title: task.title,
        details: task.details,
        attachedDataCategories: task.attachedDataCategories ?? [],
        attachedDataItemIds: task.attachedDataItemIds ?? [],
        status: 'scheduled',
        scheduledFor: nextDate,
        repeat: task.repeat,
        createdAt: new Date().toISOString(),
        deliveredAt: null,
        completedAt: null,
        completionNote: '',
      };
      store.tasks.unshift(nextTask);
    }
  }

  const channel = store.channels.find((c) => c.id === task.channelId);
  appendLog(store, {
    actorRole: session.role,
    actorId: session.userId,
    actorName: `${session.name} (${session.publicId})`,
    category: 'tasks',
    action: 'تمت المهمة',
    details: `أنهى "${session.name}" (${session.publicId}) المهمة "${task.title}" في "${channel?.name ?? task.channelId}"${
      completionNote ? ` — ملاحظة: ${completionNote}` : ''
    }`,
  });
  saveStore(store);

  broadcastAllAdminsAndOwner('task-completed');
  res.json({ task, nextTask });
});

// ============================================================================
// PROMOTION REQUESTS
// ============================================================================

app.post('/api/admin/promotions', requireAuth, (req: AuthedRequest, res) => {
  const session = req.session!;
  if (session.role !== 'admin') {
    res.status(403).json({ error: 'هذا الطلب مخصص لحسابات الأدمن فقط.' });
    return;
  }
  const admin = store.admins.find((a) => a.id === session.userId);
  if (!admin) {
    res.status(404).json({ error: 'الحساب غير موجود.' });
    return;
  }
  if (admin.rankLevel >= 15) {
    res.status(400).json({ error: 'أنت بالفعل في أعلى رتبة (15 نجمة — مشير).' });
    return;
  }
  const alreadyPending = store.promotionRequests.some(
    (p) => p.adminId === admin.id && p.status === 'pending'
  );
  if (alreadyPending) {
    res.status(409).json({ error: 'لديك طلب ترقية قيد المراجعة لدى المالك حالياً.' });
    return;
  }

  const requestedRank = clampRankLevel(req.body?.requestedRank ?? admin.rankLevel + 1);
  if (requestedRank <= admin.rankLevel) {
    res.status(400).json({ error: 'يرجى اختيار رتبة أعلى من رتبتك الحالية.' });
    return;
  }
  const reason = str(req.body?.reason, 1200);
  if (!reason) {
    res.status(400).json({ error: 'يرجى كتابة العمل أو الإنجاز الذي يبرر طلب الترقية.' });
    return;
  }

  const requestItem: PromotionRequest = {
    id: createId('prm'),
    adminId: admin.id,
    adminPublicId: admin.publicId,
    currentRank: admin.rankLevel,
    requestedRank,
    reason,
    status: 'pending',
    ownerNote: '',
    createdAt: new Date().toISOString(),
    decidedAt: null,
  };
  store.promotionRequests.unshift(requestItem);

  appendLog(store, {
    actorRole: 'admin',
    actorId: admin.id,
    actorName: `${admin.name} (${admin.publicId})`,
    category: 'promotions',
    action: 'طلب رفع رتبة',
    details: `طلب "${admin.name}" (${admin.publicId}) الترقية من ${admin.rankLevel}★ إلى ${requestedRank}★: ${reason.slice(0, 140)}`,
  });
  saveStore(store);

  broadcastEvent('sync', { reason: 'promotion-requested' }, admin.id);
  res.status(201).json({ request: requestItem });
});

app.post(
  '/api/owner/promotions/:reqId/decide',
  requireAuth,
  requireOwner,
  (req: AuthedRequest, res) => {
    const requestItem = store.promotionRequests.find((p) => p.id === req.params.reqId);
    if (!requestItem) {
      res.status(404).json({ error: 'طلب الترقية غير موجود.' });
      return;
    }
    if (requestItem.status !== 'pending') {
      res.status(400).json({ error: 'تم البت في هذا الطلب مسبقاً.' });
      return;
    }
    const decision = req.body?.decision === 'approve' ? 'approved' : 'rejected';
    const ownerNote = str(req.body?.ownerNote, 400);
    const admin = store.admins.find((a) => a.id === requestItem.adminId);

    requestItem.status = decision;
    requestItem.ownerNote = ownerNote;
    requestItem.decidedAt = new Date().toISOString();

    if (decision === 'approved' && admin) {
      const targetRank = req.body?.rankLevel
        ? clampRankLevel(req.body.rankLevel)
        : requestItem.requestedRank;
      admin.rankLevel = targetRank;
      requestItem.requestedRank = targetRank;
    }

    appendLog(store, {
      actorRole: 'owner',
      actorId: 'owner',
      actorName: `المالك (${OWNER_PUBLIC_ID})`,
      category: 'promotions',
      action: decision === 'approved' ? 'الموافقة على ترقية رتبة' : 'رفض طلب ترقية',
      details: `${admin?.name ?? requestItem.adminPublicId} (${requestItem.adminPublicId}): ${
        decision === 'approved'
          ? `تمت الترقية إلى ${requestItem.requestedRank}★`
          : 'تم رفض الطلب'
      }${ownerNote ? ` — ملاحظة: ${ownerNote}` : ''}`,
    });
    saveStore(store);

    broadcastAllAdminsAndOwner('promotion-decided');
    res.json({ request: requestItem });
  }
);

// ============================================================================
// OWNER <-> ADMIN MESSENGER CHAT
// ============================================================================

app.post('/api/messages', requireAuth, (req: AuthedRequest, res) => {
  const session = req.session!;
  const text = str(req.body?.text, 2000);
  if (!text) {
    res.status(400).json({ error: 'لا يمكن إرسال رسالة فارغة.' });
    return;
  }

  let threadAdminId = '';
  if (session.role === 'owner') {
    threadAdminId = str(req.body?.threadAdminId, 40);
    if (!store.admins.some((a) => a.id === threadAdminId)) {
      res.status(404).json({ error: 'حساب الأدمن غير موجود.' });
      return;
    }
  } else {
    threadAdminId = session.userId;
  }

  const targetAdmin = store.admins.find((a) => a.id === threadAdminId);
  const message: ChatMessage = {
    id: createId('msg'),
    threadAdminId,
    senderRole: session.role,
    senderId: session.userId,
    senderName: session.role === 'owner' ? 'المالك' : session.name,
    text,
    createdAt: new Date().toISOString(),
    readByOwner: session.role === 'owner',
    readByAdmin: session.role === 'admin',
  };
  store.messages.push(message);

  appendLog(store, {
    actorRole: session.role,
    actorId: session.userId,
    actorName: `${session.name} (${session.publicId})`,
    category: 'messages',
    action: session.role === 'owner' ? 'إرسال رسالة إلى أدمن' : 'استلام رسالة من أدمن',
    details:
      session.role === 'owner'
        ? `أرسل المالك رسالة إلى "${targetAdmin?.name ?? ''}" (${targetAdmin?.publicId ?? ''}): "${text.slice(0, 120)}"`
        : `أرسل "${session.name}" (${session.publicId}) رسالة إلى المالك: "${text.slice(0, 120)}"`,
  });
  saveStore(store);

  broadcastEvent('sync', { reason: 'message-sent' }, threadAdminId);
  res.status(201).json({ message });
});

app.post('/api/messages/mark-read', requireAuth, (req: AuthedRequest, res) => {
  const session = req.session!;
  const threadAdminId =
    session.role === 'owner' ? str(req.body?.threadAdminId, 40) : session.userId;

  let updated = false;
  for (const m of store.messages) {
    if (m.threadAdminId !== threadAdminId) continue;
    if (session.role === 'owner' && !m.readByOwner) {
      m.readByOwner = true;
      updated = true;
    } else if (session.role === 'admin' && !m.readByAdmin) {
      m.readByAdmin = true;
      updated = true;
    }
  }
  if (updated) {
    saveStore(store);
    broadcastEvent('sync', { reason: 'message-read' }, threadAdminId);
  }
  res.json({ ok: true });
});

// ============================================================================
// ADMIN <-> ADMIN PEER CHAT (ANONYMIZED BY ID, FULLY MONITORED BY OWNER)
// ============================================================================

app.post('/api/peer-messages', requireAuth, (req: AuthedRequest, res) => {
  const session = req.session!;
  if (session.role !== 'admin') {
    res.status(403).json({ error: 'استخدم مراسلة المالك لمخاطبة الأدمن.' });
    return;
  }
  const sender = store.admins.find((a) => a.id === session.userId);
  if (!sender || !sender.active) {
    res.status(403).json({ error: 'الحساب غير نشط.' });
    return;
  }

  const recipientId = str(req.body?.recipientId, 40);
  const text = str(req.body?.text, 2000);
  if (!text) {
    res.status(400).json({ error: 'لا يمكن إرسال رسالة فارغة.' });
    return;
  }
  const recipient = store.admins.find((a) => a.id === recipientId && a.active);
  if (!recipient || recipient.id === sender.id) {
    res.status(404).json({ error: 'العضو المستلم غير متاح.' });
    return;
  }

  const msg: PeerMessage = {
    id: createId('pm'),
    threadKey: makePeerThreadKey(sender.id, recipient.id),
    senderId: sender.id,
    recipientId: recipient.id,
    senderPublicId: sender.publicId,
    recipientPublicId: recipient.publicId,
    text,
    createdAt: new Date().toISOString(),
    readByRecipient: false,
  };
  store.peerMessages.push(msg);

  // Full visibility in Owner's activity log (anti-bullying moderation)
  appendLog(store, {
    actorRole: 'admin',
    actorId: sender.id,
    actorName: `${sender.name} (${sender.publicId})`,
    category: 'messages',
    action: 'رسالة بين أدمنين',
    details: `من "${sender.name}" (${sender.publicId}) إلى "${recipient.name}" (${recipient.publicId}): "${text.slice(0, 180)}"`,
  });
  saveStore(store);

  broadcastEvent('sync', { reason: 'peer-message' }, [sender.id, recipient.id]);
  res.status(201).json({ message: msg });
});

app.post('/api/peer-messages/mark-read', requireAuth, (req: AuthedRequest, res) => {
  const session = req.session!;
  if (session.role !== 'admin') {
    res.json({ ok: true });
    return;
  }
  const otherAdminId = str(req.body?.otherAdminId, 40);
  let updated = false;
  for (const m of store.peerMessages) {
    if (m.recipientId === session.userId && m.senderId === otherAdminId && !m.readByRecipient) {
      m.readByRecipient = true;
      updated = true;
    }
  }
  if (updated) {
    saveStore(store);
    broadcastEvent('sync', { reason: 'peer-message-read' }, [session.userId, otherAdminId]);
  }
  res.json({ ok: true });
});

app.delete(
  '/api/owner/peer-messages/:messageId',
  requireAuth,
  requireOwner,
  (req: AuthedRequest, res) => {
    const msg = store.peerMessages.find((m) => m.id === req.params.messageId);
    if (!msg) {
      res.status(404).json({ error: 'الرسالة غير موجودة.' });
      return;
    }
    msg.removedByOwner = true;
    msg.text = 'تم حذف هذه الرسالة من قبل المالك لمخالفة القواعد.';

    const sender = store.admins.find((a) => a.id === msg.senderId);
    const recipient = store.admins.find((a) => a.id === msg.recipientId);
    appendLog(store, {
      actorRole: 'owner',
      actorId: 'owner',
      actorName: `المالك (${OWNER_PUBLIC_ID})`,
      category: 'messages',
      action: 'حذف رسالة مخالفة بين أدمنين',
      details: `قام المالك بحذف رسالة من "${sender?.name ?? msg.senderPublicId}" (${msg.senderPublicId}) إلى "${recipient?.name ?? msg.recipientPublicId}" (${msg.recipientPublicId})`,
    });
    saveStore(store);

    broadcastEvent('sync', { reason: 'peer-message-removed' }, [msg.senderId, msg.recipientId]);
    res.json({ ok: true });
  }
);

// ============================================================================
// OWNER: SEPARATE LINK REGISTRY TABLE (DUPLICATE DETECTION + IMPORT/EXPORT)
// ============================================================================

function parseSanitizedUrlList(raw: unknown): { urls: string[]; normalizedUrls: string[]; invalidCount: number } {
  const candidates: string[] = [];
  if (Array.isArray(raw)) {
    for (const item of raw) {
      if (typeof item === 'string' && item.trim()) candidates.push(item.trim());
    }
  } else if (typeof raw === 'string' && raw.trim()) {
    candidates.push(raw.trim());
  }
  const urls: string[] = [];
  const normalizedUrls: string[] = [];
  let invalidCount = 0;
  for (const c of candidates) {
    const safe = sanitizeHttpUrl(c);
    if (!safe) {
      invalidCount += 1;
      continue;
    }
    urls.push(safe);
    normalizedUrls.push(normalizeLinkUrl(safe));
  }
  return { urls, normalizedUrls, invalidCount };
}

function findFirstDuplicateAcrossRows(
  normalizedUrls: string[],
  excludeRowId?: string
): { rowId: string; channelName: string; normalizedUrl: string } | null {
  for (const norm of normalizedUrls) {
    for (const r of store.linkRegistry) {
      if (excludeRowId && r.id === excludeRowId) continue;
      if ((r.normalizedUrls ?? []).includes(norm)) {
        return { rowId: r.id, channelName: r.channelName, normalizedUrl: norm };
      }
    }
  }
  return null;
}

app.post('/api/owner/link-registry', requireAuth, requireOwner, (req: AuthedRequest, res) => {
  const channelName = str(req.body?.channelName, 120);
  const { urls, normalizedUrls, invalidCount } = parseSanitizedUrlList(
    req.body?.urls ?? req.body?.url
  );
  const rating = clampRating1to10(req.body?.rating ?? 5);
  const notes = str(req.body?.notes, 500);
  const allowDuplicate = Boolean(req.body?.allowDuplicate);

  if (!channelName) {
    res.status(400).json({ error: 'يرجى إدخال اسم القناة.' });
    return;
  }
  if (invalidCount > 0) {
    res.status(400).json({ error: 'يوجد رابط غير صالح. يرجى التأكد من أن جميع الروابط بصيغة http أو https.' });
    return;
  }
  if (urls.length === 0) {
    res.status(400).json({ error: 'يرجى إدخال رابط واحد على الأقل.' });
    return;
  }

  const dup = findFirstDuplicateAcrossRows(normalizedUrls);
  if (dup && !allowDuplicate) {
    res.status(409).json({
      error: `تحذير: يوجد رابط مكرر ومسجّل بالفعل باسم القناة "${dup.channelName}".`,
      duplicateOf: { id: dup.rowId, channelName: dup.channelName },
    });
    return;
  }

  const now = new Date().toISOString();
  const row: LinkRegistryRow = {
    id: createId('lr'),
    channelName,
    urls,
    normalizedUrls,
    rating,
    notes,
    createdAt: now,
    updatedAt: now,
  };
  store.linkRegistry.unshift(row);

  appendLog(store, {
    actorRole: 'owner',
    actorId: 'owner',
    actorName: `المالك (${OWNER_PUBLIC_ID})`,
    category: 'links',
    action: 'إضافة قناة في جدول الروابط',
    details: `القناة: "${channelName}" · الروابط: ${urls.length} · التقييم: ${rating}/10${
      dup ? ` (مكرر مع "${dup.channelName}")` : ''
    }`,
  });
  saveStore(store);
  broadcastEvent('sync', { reason: 'link-registry-added' });
  res.status(201).json({
    row,
    duplicateOf: dup ? { id: dup.rowId, channelName: dup.channelName } : null,
  });
});

app.patch('/api/owner/link-registry/:rowId', requireAuth, requireOwner, (req: AuthedRequest, res) => {
  const row = store.linkRegistry.find((r) => r.id === req.params.rowId);
  if (!row) {
    res.status(404).json({ error: 'الصف غير موجود.' });
    return;
  }
  const channelName =
    typeof req.body?.channelName === 'string' ? str(req.body.channelName, 120) : row.channelName;
  const rating = req.body?.rating !== undefined ? clampRating1to10(req.body.rating) : row.rating;
  const notes = typeof req.body?.notes === 'string' ? str(req.body.notes, 500) : row.notes;
  const allowDuplicate = Boolean(req.body?.allowDuplicate);

  let nextUrls = row.urls;
  let nextNormalized = row.normalizedUrls;
  if (req.body?.urls !== undefined || req.body?.url !== undefined) {
    const parsed = parseSanitizedUrlList(req.body?.urls ?? req.body?.url);
    if (parsed.invalidCount > 0) {
      res.status(400).json({ error: 'يوجد رابط غير صالح.' });
      return;
    }
    if (parsed.urls.length === 0) {
      res.status(400).json({ error: 'يجب الإبقاء على رابط واحد على الأقل.' });
      return;
    }
    nextUrls = parsed.urls;
    nextNormalized = parsed.normalizedUrls;
  }

  if (!channelName) {
    res.status(400).json({ error: 'اسم القناة مطلوب.' });
    return;
  }

  const dup =
    req.body?.urls !== undefined || req.body?.url !== undefined
      ? findFirstDuplicateAcrossRows(nextNormalized, row.id)
      : null;
  if (dup && !allowDuplicate) {
    res.status(409).json({
      error: `تحذير: يوجد رابط مكرر ومسجّل بالفعل باسم القناة "${dup.channelName}".`,
      duplicateOf: { id: dup.rowId, channelName: dup.channelName },
    });
    return;
  }

  row.channelName = channelName;
  row.urls = nextUrls;
  row.normalizedUrls = nextNormalized;
  row.rating = rating;
  row.notes = notes;
  row.updatedAt = new Date().toISOString();

  appendLog(store, {
    actorRole: 'owner',
    actorId: 'owner',
    actorName: `المالك (${OWNER_PUBLIC_ID})`,
    category: 'links',
    action: 'تعديل صف في جدول الروابط',
    details: `تم تعديل "${channelName}" · الروابط: ${nextUrls.length} · التقييم: ${rating}/10`,
  });
  saveStore(store);
  broadcastEvent('sync', { reason: 'link-registry-updated' });
  res.json({
    row,
    duplicateOf: dup ? { id: dup.rowId, channelName: dup.channelName } : null,
  });
});

app.delete('/api/owner/link-registry/:rowId', requireAuth, requireOwner, (req: AuthedRequest, res) => {
  const idx = store.linkRegistry.findIndex((r) => r.id === req.params.rowId);
  if (idx === -1) {
    res.status(404).json({ error: 'الصف غير موجود.' });
    return;
  }
  const [removed] = store.linkRegistry.splice(idx, 1);
  appendLog(store, {
    actorRole: 'owner',
    actorId: 'owner',
    actorName: `المالك (${OWNER_PUBLIC_ID})`,
    category: 'links',
    action: 'حذف صف من جدول الروابط',
    details: `تم حذف "${removed.channelName}"`,
  });
  saveStore(store);
  broadcastEvent('sync', { reason: 'link-registry-deleted' });
  res.json({ ok: true });
});

app.post(
  '/api/owner/link-registry/import',
  requireAuth,
  requireOwner,
  express.json({ limit: '10mb' }),
  (req: AuthedRequest, res) => {
    const rawRows = Array.isArray(req.body?.rows) ? req.body.rows : [];
    const skipDuplicates = req.body?.skipDuplicates !== false;
    if (rawRows.length === 0) {
      res.status(400).json({ error: 'الملف لا يحتوي على صفوف صالحة للاستيراد.' });
      return;
    }

    const byNormalized = new Map<string, string>();
    for (const r of store.linkRegistry) {
      for (const n of r.normalizedUrls ?? []) {
        byNormalized.set(n, r.channelName);
      }
    }

    let addedCount = 0;
    let invalidCount = 0;
    const skippedDuplicates: { url: string; channelName: string; existingChannelName: string }[] = [];
    const now = new Date().toISOString();

    for (const raw of rawRows) {
      if (!raw || typeof raw !== 'object') {
        invalidCount += 1;
        continue;
      }
      const rec = raw as {
        channelName?: unknown;
        urls?: unknown;
        url?: unknown;
        rating?: unknown;
        notes?: unknown;
      };
      const channelName = str(rec.channelName, 120);
      const parsed = parseSanitizedUrlList(rec.urls ?? rec.url);
      if (!channelName || parsed.urls.length === 0) {
        invalidCount += 1;
        continue;
      }

      const finalUrls: string[] = [];
      const finalNorms: string[] = [];
      for (let i = 0; i < parsed.urls.length; i++) {
        const u = parsed.urls[i];
        const norm = parsed.normalizedUrls[i];
        const existingName = byNormalized.get(norm);
        if (existingName && skipDuplicates) {
          skippedDuplicates.push({
            url: u,
            channelName,
            existingChannelName: existingName,
          });
          continue;
        }
        finalUrls.push(u);
        finalNorms.push(norm);
        if (!existingName) {
          byNormalized.set(norm, channelName);
        }
      }

      if (finalUrls.length === 0) continue;

      store.linkRegistry.unshift({
        id: createId('lr'),
        channelName,
        urls: finalUrls,
        normalizedUrls: finalNorms,
        rating: clampRating1to10(rec.rating ?? 5),
        notes: str(rec.notes, 500),
        createdAt: now,
        updatedAt: now,
      });
      addedCount += 1;
    }

    appendLog(store, {
      actorRole: 'owner',
      actorId: 'owner',
      actorName: `المالك (${OWNER_PUBLIC_ID})`,
      category: 'links',
      action: 'استيراد جدول روابط',
      details: `تمت إضافة ${addedCount} · مكرر تم تجاهله: ${skippedDuplicates.length} · غير صالح: ${invalidCount}`,
    });
    saveStore(store);
    broadcastEvent('sync', { reason: 'link-registry-imported' });
    res.json({ addedCount, skippedDuplicates, invalidCount });
  }
);

// ============================================================================
// 10-CATEGORY DATA VAULT (TEXTS / IMAGES / VIDEOS + CROSS-CHANNEL SHARING)
// ============================================================================

app.get('/api/media/:fileName', (req, res) => {
  const mt = typeof req.query.mt === 'string' ? req.query.mt : undefined;
  const verified = verifyMediaToken(mt);
  if (!verified) {
    res.status(401).json({ error: 'صلاحية عرض الوسائط غير متوفرة أو منتهية.' });
    return;
  }
  const safeName = sanitizeSafeFileName(req.params.fileName);
  if (!safeName) {
    res.status(400).json({ error: 'اسم ملف غير صالح.' });
    return;
  }
  const item = store.dataVaultItems.find((i) => i.mediaFileName === safeName);
  if (!item) {
    res.status(404).json({ error: 'الملف غير موجود.' });
    return;
  }

  // Enforce strict per-admin access control on media files
  if (verified.role === 'admin') {
    const admin = store.admins.find((a) => a.id === verified.userId && a.active);
    if (!admin) {
      res.status(403).json({ error: 'غير مصرح لك بعرض هذا الملف.' });
      return;
    }
    const visibleAllowedIds = new Set(
      store.channels
        .filter((ch) => ch.visibleToAdmins && admin.channelIds.includes(ch.id))
        .map((ch) => ch.id)
    );
    const hasDirectAccess =
      visibleAllowedIds.has(item.channelId) ||
      item.sharedWithChannelIds.some((tid) => visibleAllowedIds.has(tid)) ||
      store.dataShares.some(
        (sh) =>
          sh.sourceChannelId === item.channelId &&
          sh.categoryId === item.categoryId &&
          sh.targetChannelIds.some((tid) => visibleAllowedIds.has(tid))
      );
    const hasTaskAccess = store.tasks.some(
      (t) =>
        t.adminId === admin.id &&
        t.status !== 'scheduled' &&
        ((t.attachedDataItemIds ?? []).includes(item.id) ||
          (t.channelId === item.channelId &&
            (t.attachedDataCategories ?? []).includes(item.categoryId)))
    );
    if (!hasDirectAccess && !hasTaskAccess) {
      res.status(403).json({ error: 'غير مصرح لك بعرض هذا الملف.' });
      return;
    }
  }

  ensureDataDirs();
  const fullPath = path.join(UPLOADS_DIR, safeName);
  if (!fs.existsSync(fullPath)) {
    res.status(404).json({ error: 'الملف غير موجود على القرص.' });
    return;
  }

  const stat = fs.statSync(fullPath);
  const contentType = item.mediaMimeType || 'application/octet-stream';
  res.setHeader('Content-Type', contentType);
  res.setHeader('X-Content-Type-Options', 'nosniff');
  res.setHeader('Accept-Ranges', 'bytes');

  const range = req.headers.range;
  if (range) {
    const match = /bytes=(\d*)-(\d*)/.exec(range);
    if (match) {
      const start = match[1] ? Number(match[1]) : 0;
      const end = match[2] ? Math.min(Number(match[2]), stat.size - 1) : stat.size - 1;
      if (start <= end && start < stat.size) {
        res.status(206);
        res.setHeader('Content-Range', `bytes ${start}-${end}/${stat.size}`);
        res.setHeader('Content-Length', String(end - start + 1));
        fs.createReadStream(fullPath, { start, end }).pipe(res);
        return;
      }
    }
  }
  res.setHeader('Content-Length', String(stat.size));
  fs.createReadStream(fullPath).pipe(res);
});

app.post('/api/vault/items', requireAuth, (req: AuthedRequest, res) => {
  const session = req.session!;
  const channelId = str(req.body?.channelId, 40);
  const categoryIdRaw = req.body?.categoryId;
  const title = str(req.body?.title, 140);
  const textContent = typeof req.body?.textContent === 'string' ? req.body.textContent.trim().slice(0, 8000) : '';
  const externalUrlRaw = typeof req.body?.externalUrl === 'string' ? req.body.externalUrl.trim() : '';

  const channel = store.channels.find((c) => c.id === channelId);
  if (!channel) {
    res.status(404).json({ error: 'القناة غير موجودة.' });
    return;
  }
  if (!isValidDataCategoryId(categoryIdRaw)) {
    res.status(400).json({ error: 'نوع البيانات غير صالح.' });
    return;
  }
  const catMeta = DATA_CATEGORY_MAP[categoryIdRaw];
  if (!title) {
    res.status(400).json({ error: 'يرجى إدخال عنوان للعنصر.' });
    return;
  }

  if (session.role === 'admin') {
    const admin = store.admins.find((a) => a.id === session.userId && a.active);
    if (
      !admin ||
      !channel.visibleToAdmins ||
      !admin.channelIds.includes(channel.id) ||
      !admin.canAddStorage
    ) {
      res.status(403).json({ error: 'ليست لديك صلاحية الإضافة داخل قسم البيانات لهذه القناة.' });
      return;
    }
  }

  let safeExternalUrl: string | null = null;
  if (catMeta.mediaKind === 'text') {
    if (!textContent) {
      res.status(400).json({ error: 'هذا القسم مخصص للنصوص فقط. يرجى كتابة النص.' });
      return;
    }
  } else {
    safeExternalUrl = sanitizeHttpUrl(externalUrlRaw);
    if (!safeExternalUrl) {
      res.status(400).json({
        error:
          catMeta.mediaKind === 'image'
            ? 'هذا القسم مخصص للصور فقط. يرجى رفع ملف صورة أو إدخال رابط صورة صالح.'
            : 'هذا القسم مخصص للفيديوهات فقط. يرجى رفع ملف فيديو أو إدخال رابط فيديو صالح.',
      });
      return;
    }
  }

  const validChannelIds = new Set(store.channels.map((c) => c.id));
  const sharedWithChannelIds: string[] =
    session.role === 'owner' && Array.isArray(req.body?.sharedWithChannelIds)
      ? Array.from(
          new Set<string>(
            req.body.sharedWithChannelIds.filter(
              (id: unknown): id is string =>
                typeof id === 'string' && validChannelIds.has(id) && id !== channel.id
            )
          )
        )
      : [];

  const now = new Date().toISOString();
  const item: DataVaultItem = {
    id: createId('dv'),
    channelId: channel.id,
    sharedWithChannelIds,
    categoryId: categoryIdRaw,
    mediaKind: catMeta.mediaKind,
    title,
    textContent: catMeta.mediaKind === 'text' ? textContent : '',
    mediaFileName: null,
    mediaMimeType: null,
    mediaSizeBytes: 0,
    externalUrl: safeExternalUrl,
    createdByRole: session.role,
    createdById: session.userId,
    createdByName: session.role === 'owner' ? 'المالك' : session.name,
    createdAt: now,
    updatedAt: now,
  };
  store.dataVaultItems.unshift(item);

  appendLog(store, {
    actorRole: session.role,
    actorId: session.userId,
    actorName: `${session.name} (${session.publicId})`,
    category: 'vault',
    action: `إضافة في قسم البيانات (${catMeta.title})`,
    details: `القناة: "${channel.name}" · "${title}"`,
  });
  saveStore(store);
  broadcastAllAdminsAndOwner('vault-item-added');
  res.status(201).json({ item });
});

app.post(
  '/api/vault/upload',
  requireAuth,
  express.raw({
    type: ['image/*', 'video/*', 'application/octet-stream'],
    limit: '45mb',
  }),
  (req: AuthedRequest, res) => {
    const session = req.session!;
    const channelId = str(req.query.channelId, 40);
    const categoryIdRaw = req.query.categoryId;
    const title = str(req.query.title, 140);
    const sharedRaw = typeof req.query.sharedWithChannelIds === 'string' ? req.query.sharedWithChannelIds : '';

    const channel = store.channels.find((c) => c.id === channelId);
    if (!channel) {
      res.status(404).json({ error: 'القناة غير موجودة.' });
      return;
    }
    if (!isValidDataCategoryId(categoryIdRaw)) {
      res.status(400).json({ error: 'نوع القسم غير صالح.' });
      return;
    }
    const catMeta = DATA_CATEGORY_MAP[categoryIdRaw];
    if (catMeta.mediaKind === 'text') {
      res.status(400).json({ error: 'هذا القسم مخصص للنصوص فقط ولا يقبل رفع ملفات.' });
      return;
    }

    if (session.role === 'admin') {
      const admin = store.admins.find((a) => a.id === session.userId && a.active);
      if (
        !admin ||
        !channel.visibleToAdmins ||
        !admin.channelIds.includes(channel.id) ||
        !admin.canAddStorage
      ) {
        res.status(403).json({ error: 'ليست لديك صلاحية رفع ملفات داخل هذه القناة.' });
        return;
      }
    }

    const mime = (req.headers['content-type'] || '').split(';')[0].trim().toLowerCase();
    const ext =
      catMeta.mediaKind === 'image' ? ALLOWED_IMAGE_MIMES[mime] : ALLOWED_VIDEO_MIMES[mime];
    if (!ext) {
      res.status(400).json({
        error:
          catMeta.mediaKind === 'image'
            ? 'هذا القسم يقبل الصور فقط (PNG, JPG, WebP, GIF).'
            : 'هذا القسم يقبل الفيديوهات فقط (MP4, WebM, MOV, M4V).',
      });
      return;
    }

    const buf = req.body as Buffer;
    if (!Buffer.isBuffer(buf) || buf.length === 0) {
      res.status(400).json({ error: 'لم يتم استلام بيانات الملف.' });
      return;
    }
    const maxBytes = catMeta.mediaKind === 'image' ? 12 * 1024 * 1024 : 45 * 1024 * 1024;
    if (buf.length > maxBytes) {
      res.status(400).json({
        error:
          catMeta.mediaKind === 'image'
            ? 'حجم الصورة يتجاوز الحد المسموح (12 ميجابايت).'
            : 'حجم الفيديو يتجاوز الحد المسموح (45 ميجابايت).',
      });
      return;
    }

    ensureDataDirs();
    const fileName = `${createId('med')}.${ext}`;
    fs.writeFileSync(path.join(UPLOADS_DIR, fileName), buf);

    const validChannelIds = new Set(store.channels.map((c) => c.id));
    const sharedWithChannelIds: string[] =
      session.role === 'owner' && sharedRaw
        ? Array.from(
            new Set<string>(
              sharedRaw
                .split(',')
                .map((s) => s.trim())
                .filter((id) => validChannelIds.has(id) && id !== channel.id)
            )
          )
        : [];

    const now = new Date().toISOString();
    const item: DataVaultItem = {
      id: createId('dv'),
      channelId: channel.id,
      sharedWithChannelIds,
      categoryId: categoryIdRaw,
      mediaKind: catMeta.mediaKind,
      title: title || `ملف ${catMeta.mediaKind === 'image' ? 'صورة' : 'فيديو'}`,
      textContent: '',
      mediaFileName: fileName,
      mediaMimeType: mime,
      mediaSizeBytes: buf.length,
      externalUrl: null,
      createdByRole: session.role,
      createdById: session.userId,
      createdByName: session.role === 'owner' ? 'المالك' : session.name,
      createdAt: now,
      updatedAt: now,
    };
    store.dataVaultItems.unshift(item);

    appendLog(store, {
      actorRole: session.role,
      actorId: session.userId,
      actorName: `${session.name} (${session.publicId})`,
      category: 'vault',
      action: `رفع ${catMeta.mediaKind === 'image' ? 'صورة' : 'فيديو'} في قسم البيانات`,
      details: `${catMeta.title} · القناة: "${channel.name}" · "${item.title}"`,
    });
    saveStore(store);
    broadcastAllAdminsAndOwner('vault-media-uploaded');
    res.status(201).json({ item });
  }
);

app.patch('/api/vault/items/:itemId', requireAuth, (req: AuthedRequest, res) => {
  const session = req.session!;
  const item = store.dataVaultItems.find((v) => v.id === req.params.itemId);
  if (!item) {
    res.status(404).json({ error: 'العنصر غير موجود.' });
    return;
  }
  if (session.role === 'admin' && item.createdById !== session.userId) {
    res.status(403).json({ error: 'يمكنك تعديل العناصر التي أضفتها فقط.' });
    return;
  }

  if (typeof req.body?.title === 'string') {
    const t = str(req.body.title, 140);
    if (!t) {
      res.status(400).json({ error: 'العنوان لا يمكن أن يكون فارغاً.' });
      return;
    }
    item.title = t;
  }
  if (item.mediaKind === 'text' && typeof req.body?.textContent === 'string') {
    item.textContent = req.body.textContent.trim().slice(0, 8000);
  }
  if (session.role === 'owner' && Array.isArray(req.body?.sharedWithChannelIds)) {
    const valid = new Set(store.channels.map((c) => c.id));
    item.sharedWithChannelIds = Array.from(
      new Set<string>(
        req.body.sharedWithChannelIds.filter(
          (id: unknown): id is string =>
            typeof id === 'string' && valid.has(id) && id !== item.channelId
        )
      )
    );
  }
  item.updatedAt = new Date().toISOString();
  saveStore(store);
  broadcastAllAdminsAndOwner('vault-item-updated');
  res.json({ item });
});

app.delete('/api/vault/items/:itemId', requireAuth, (req: AuthedRequest, res) => {
  const session = req.session!;
  const idx = store.dataVaultItems.findIndex((v) => v.id === req.params.itemId);
  if (idx === -1) {
    res.status(404).json({ error: 'العنصر غير موجود.' });
    return;
  }
  const item = store.dataVaultItems[idx];
  if (session.role === 'admin' && item.createdById !== session.userId) {
    res.status(403).json({ error: 'لا يمكنك حذف عنصر لم تضفه.' });
    return;
  }
  store.dataVaultItems.splice(idx, 1);

  if (item.mediaFileName) {
    const safe = sanitizeSafeFileName(item.mediaFileName);
    if (safe) {
      const fullPath = path.join(UPLOADS_DIR, safe);
      if (fs.existsSync(fullPath)) {
        try {
          fs.unlinkSync(fullPath);
        } catch {
          // ignore
        }
      }
    }
  }

  appendLog(store, {
    actorRole: session.role,
    actorId: session.userId,
    actorName: `${session.name} (${session.publicId})`,
    category: 'vault',
    action: 'حذف عنصر من قسم البيانات',
    details: `تم حذف "${item.title}"`,
  });
  saveStore(store);
  broadcastAllAdminsAndOwner('vault-item-deleted');
  res.json({ ok: true });
});

app.put('/api/owner/vault/shares', requireAuth, requireOwner, (req: AuthedRequest, res) => {
  const sourceChannelId = str(req.body?.sourceChannelId, 40);
  const categoryIdRaw = req.body?.categoryId;
  if (!store.channels.some((c) => c.id === sourceChannelId)) {
    res.status(404).json({ error: 'القناة المصدر غير موجودة.' });
    return;
  }
  if (!isValidDataCategoryId(categoryIdRaw)) {
    res.status(400).json({ error: 'القسم غير صالح.' });
    return;
  }
  const valid = new Set(store.channels.map((c) => c.id));
  const targetChannelIds: string[] = Array.isArray(req.body?.targetChannelIds)
    ? Array.from(
        new Set<string>(
          req.body.targetChannelIds.filter(
            (id: unknown): id is string =>
              typeof id === 'string' && valid.has(id) && id !== sourceChannelId
          )
        )
      )
    : [];

  let share = store.dataShares.find(
    (s) => s.sourceChannelId === sourceChannelId && s.categoryId === categoryIdRaw
  );
  const now = new Date().toISOString();
  if (!share) {
    share = {
      id: createId('sh'),
      sourceChannelId,
      categoryId: categoryIdRaw,
      targetChannelIds,
      updatedAt: now,
    };
    store.dataShares.push(share);
  } else {
    share.targetChannelIds = targetChannelIds;
    share.updatedAt = now;
  }

  const srcCh = store.channels.find((c) => c.id === sourceChannelId);
  appendLog(store, {
    actorRole: 'owner',
    actorId: 'owner',
    actorName: `المالك (${OWNER_PUBLIC_ID})`,
    category: 'vault',
    action: 'تحديث مشاركة قسم بيانات',
    details: `${DATA_CATEGORY_MAP[categoryIdRaw].title} من "${srcCh?.name ?? ''}" إلى ${targetChannelIds.length} قناة`,
  });
  saveStore(store);
  broadcastAllAdminsAndOwner('vault-share-updated');
  res.json({ share });
});

// ============================================================================
// ENCRYPTED FULL-SITE BACKUP & RESTORE (AES-256-GCM + SCRYPT)
// ============================================================================

app.post('/api/owner/backup/export', requireAuth, requireOwner, (req: AuthedRequest, res) => {
  const passphrase = typeof req.body?.passphrase === 'string' ? req.body.passphrase : '';
  if (passphrase.length < 6 || passphrase.length > 128) {
    res.status(400).json({ error: 'اختر كلمة سر تشفير من 6 أحرف على الأقل.' });
    return;
  }

  appendLog(store, {
    actorRole: 'owner',
    actorId: 'owner',
    actorName: `المالك (${OWNER_PUBLIC_ID})`,
    category: 'backup',
    action: 'تصدير نسخة مشفرة كاملة للموقع',
    details: `تم تصدير جميع بيانات الموقع (${store.channels.length} قناة، ${store.admins.length} أدمن، ${store.tasks.length} مهمة، ${store.dataVaultItems.length} عنصر بيانات، ${store.linkRegistry.length} رابط)`,
  });
  saveStore(store);

  const backupPayload: FullBackupPayload = {
    exportedAt: new Date().toISOString(),
    store,
    mediaFiles: readAllUploadedMedia(),
  };
  const envelope = encryptJsonPayload(backupPayload, passphrase, 'full');
  const fileName = `56995-full-backup-${new Date().toISOString().slice(0, 10)}.56995.enc`;
  res.json({ fileName, envelope });
});

app.post(
  '/api/owner/backup/import',
  requireAuth,
  requireOwner,
  express.json({ limit: '90mb' }),
  (req: AuthedRequest, res) => {
    const passphrase = typeof req.body?.passphrase === 'string' ? req.body.passphrase : '';
    const envelope = req.body?.envelope;
    if (!passphrase) {
      res.status(400).json({ error: 'أدخل كلمة سر التشفير لفك الملف.' });
      return;
    }

    let decrypted: FullBackupPayload;
    try {
      decrypted = decryptBackupEnvelope<FullBackupPayload>(envelope, passphrase);
    } catch (err) {
      res.status(400).json({
        error: err instanceof Error ? err.message : 'تعذر فك تشفير الملف.',
      });
      return;
    }

    if (
      !decrypted ||
      typeof decrypted !== 'object' ||
      !decrypted.store ||
      !Array.isArray(decrypted.store.channels) ||
      decrypted.store.channels.length === 0
    ) {
      res.status(400).json({ error: 'بيانات النسخة الاحتياطية غير مكتملة أو تالفة.' });
      return;
    }

    // Restore media files safely
    const mediaList = Array.isArray(decrypted.mediaFiles) ? decrypted.mediaFiles : [];
    replaceAllUploadedMedia(mediaList);

    // Replace in-memory store fields safely
    const next = decrypted.store;
    store.ownerCredential = next.ownerCredential ?? store.ownerCredential;
    store.nextAdminNumericId =
      typeof next.nextAdminNumericId === 'number' ? next.nextAdminNumericId : 1001;
    store.lastConfirmedMondayKey = next.lastConfirmedMondayKey ?? null;
    store.channels = next.channels;
    store.storageItems = Array.isArray(next.storageItems) ? next.storageItems : [];
    store.linkRegistry = Array.isArray(next.linkRegistry) ? next.linkRegistry : [];
    store.dataVaultItems = Array.isArray(next.dataVaultItems) ? next.dataVaultItems : [];
    store.dataShares = Array.isArray(next.dataShares) ? next.dataShares : [];
    store.admins = Array.isArray(next.admins) ? next.admins : [];
    store.tasks = Array.isArray(next.tasks) ? next.tasks : [];
    store.balanceEntries = Array.isArray(next.balanceEntries) ? next.balanceEntries : [];
    store.messages = Array.isArray(next.messages) ? next.messages : [];
    store.peerMessages = Array.isArray(next.peerMessages) ? next.peerMessages : [];
    store.promotionRequests = Array.isArray(next.promotionRequests) ? next.promotionRequests : [];
    store.activityLogs = Array.isArray(next.activityLogs) ? next.activityLogs : [];

    // Ensure 1..15 rank compatibility
    for (const a of store.admins) {
      a.rankLevel = clampRankLevel(a.rankLevel);
    }

    appendLog(store, {
      actorRole: 'owner',
      actorId: 'owner',
      actorName: `المالك (${OWNER_PUBLIC_ID})`,
      category: 'backup',
      action: 'استيراد نسخة مشفرة كاملة للموقع',
      details: `تمت استعادة الموقع بالكامل (${store.channels.length} قناة، ${store.admins.length} أدمن، ${store.dataVaultItems.length} عنصر بيانات، ${mediaList.length} ملف وسائط)`,
    });
    saveStore(store);
    broadcastAllAdminsAndOwner('backup-restored');

    res.json({
      ok: true,
      summary: {
        channels: store.channels.length,
        admins: store.admins.length,
        tasks: store.tasks.length,
        vaultItems: store.dataVaultItems.length,
        linkRows: store.linkRegistry.length,
        mediaFiles: mediaList.length,
      },
    });
  }
);

app.post('/api/admin/backup/export', requireAuth, (req: AuthedRequest, res) => {
  const session = req.session!;
  if (session.role !== 'admin') {
    res.status(403).json({ error: 'استخدم التصدير الكامل من صفحة المالك.' });
    return;
  }
  const passphrase = typeof req.body?.passphrase === 'string' ? req.body.passphrase : '';
  if (passphrase.length < 6 || passphrase.length > 128) {
    res.status(400).json({ error: 'اختر كلمة سر تشفير من 6 أحرف على الأقل.' });
    return;
  }
  const admin = store.admins.find((a) => a.id === session.userId);
  if (!admin) {
    res.status(404).json({ error: 'الحساب غير موجود.' });
    return;
  }
  const personalPayload = {
    exportedAt: new Date().toISOString(),
    profile: stripAdminSecret(admin),
    tasks: store.tasks.filter((t) => t.adminId === admin.id && t.status !== 'scheduled'),
    balanceEntries: store.balanceEntries.filter((b) => b.adminId === admin.id),
    messages: store.messages.filter((m) => m.threadAdminId === admin.id),
    promotionRequests: store.promotionRequests.filter((p) => p.adminId === admin.id),
  };
  const envelope = encryptJsonPayload(personalPayload, passphrase, 'admin-personal');
  const fileName = `56995-${admin.publicId}-backup-${new Date().toISOString().slice(0, 10)}.56995.enc`;
  res.json({ fileName, envelope });
});

// Unknown API routes -> JSON 404
app.use('/api', (_req, res) => {
  res.status(404).json({ error: 'المسار غير موجود.' });
});

// ============================================================================
// VITE DEV MIDDLEWARE / PRODUCTION STATIC SERVING
// ============================================================================

async function startServer(): Promise<void> {
  const isProd = process.env.NODE_ENV === 'production';
  if (isProd) {
    const distDir = path.resolve(process.cwd(), 'dist');
    app.use(express.static(distDir));
    app.get('*', (_req, res) => {
      const indexFile = path.join(distDir, 'index.html');
      if (fs.existsSync(indexFile)) {
        res.sendFile(indexFile);
      } else {
        res.status(404).send('Build output not found.');
      }
    });
  } else {
    const { createServer: createViteServer } = await import('vite');
    const vite = await createViteServer({
      server: { middlewareMode: true },
      appType: 'spa',
    });
    app.use(vite.middlewares);
  }

  app.listen(PORT, '0.0.0.0', () => {
    console.log(`56995 server listening on http://0.0.0.0:${PORT}`);
  });
}

startServer().catch((err) => {
  console.error('Failed to start 56995 server:', err);
  process.exit(1);
});
