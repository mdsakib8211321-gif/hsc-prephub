#!/usr/bin/env node
"use strict";
/**
 * HSC PrepHub – shared-database server (MongoDB Atlas version)
 *
 *  - Sob data MongoDB-r alada alada collection-e save hoy:
 *      students, courses, notices, payments, messages, quizzes, quizResults, settings, sessions
 *  - Login session-o MongoDB-te thake, tai restart/redeploy-e logout hoy na.
 *  - Video/PDF/image MongoDB GridFS-e save hoy (Render-er disk-er upor nirbhor kore na).
 *
 *  Render Environment Variable: MONGODB_URI = mongodb+srv://...
 */
const http = require("http");
const fs = require("fs");
const path = require("path");
const crypto = require("crypto");
let webpush = null; try { webpush = require("web-push"); } catch { console.log("web-push না থাকায় নোটিফিকেশন বন্ধ (npm i web-push)"); }
const https = require("https");
const mongoose = require("mongoose");
const { promisify } = require("util");
const pbkdf2 = promisify(crypto.pbkdf2);

const PORT = Number(process.env.PORT) || process.env.PORT || 3000;
const HOST = process.env.HOST || "0.0.0.0";
const MONGODB_URI = process.env.MONGODB_URI;
const DATA_DIR = path.resolve(process.env.DATA_DIR || path.join(__dirname, "data")); // shudhu purono db.json import-er jonno
const DB_FILE = path.join(DATA_DIR, "db.json");
const INDEX_FILE = path.join(__dirname, "public", "index.html");
const MAX_BODY = (Number(process.env.MAX_BODY_MB) || 500) * 1024 * 1024;
const SESSION_MS = 180 * 24 * 3600 * 1000; // 180 din (use korle abar barhe)
const TRUST_PROXY = process.env.TRUST_PROXY === "1";
const DEFAULT_ADMIN_HASH = "301afa612ee582e4e918ec287098f3342fd2bb7cd59a934814fa7e403a67beb0";
const SHARED = ["students", "payments", "messages", "quizResults"];

let ready = false;   // MongoDB connect hole true hoy

/* ---------- helpers ---------- */
const sha256 = (s) => crypto.createHash("sha256").update(s).digest("hex");
const isObj = (v) => v && typeof v === "object" && !Array.isArray(v);
const isHex64 = (v) => typeof v === "string" && /^[a-f0-9]{64}$/.test(v);
const arr = (v) => (Array.isArray(v) ? v : []);
const str = (v, max) => String(v == null ? "" : v).slice(0, max);
const uid = () => "x" + Date.now().toString(36) + Math.random().toString(36).slice(2, 7);
function safeEq(a, b) {
  const x = Buffer.from(String(a)), y = Buffer.from(String(b));
  return x.length === y.length && crypto.timingSafeEqual(x, y);
}
/* ---------- database ---------- */
function defaults() {
  return {
    rev: 1,
    adminUser: "BILLU",
    adminPassHash: DEFAULT_ADMIN_HASH,
    admins: [{ id: "owner", username: "BILLU", passHash: DEFAULT_ADMIN_HASH, name: "Admin", owner: true, created: new Date().toISOString() }],
    theme: "violet",
    students: [],
    courses: [{
      id: "c1", title: "HSC ICT পূর্ণাঙ্গ কোর্স",
      desc: "বেসিক থেকে এডভান্সড কোডিং ও আইসিটি প্রস্তুতি", price: 1200,
      thumb: "https://images.unsplash.com/photo-1555066931-4365d14bab8c?w=600&auto=format&fit=crop&q=80",
      chapters: [{ id: "ch1", title: "অধ্যায় ১: তথ্য ও যোগাযোগ প্রযুক্তি", classes: [{
        id: "cl1", title: "লেকচার ১: বিশ্বগ্রাম ও ভার্চুয়াল রিয়েলিটি", videoType: "yt",
        videoSource: "https://www.youtube.com/watch?v=qz0aGYrrlhU",
        pdfs: ["https://www.w3.org/WAI/ER/tests/xhtml/testfiles/resources/pdf/dummy.pdf"], isFree: true }] }]
    }],
    notices: [{ id: "n1", title: "স্বাগতম", body: "HSC PrepHub এ আপনাকে স্বাগতম।", date: new Date().toISOString() }],
    payments: [], messages: [], quizzes: [], quizResults: [], coupons: [], progress: [], games: [], robots: [], hiddenRobots: [], robotVoices: [],
    numbers: { bkash: "01700000000", nagad: "01800000000" }
  };
}
function normalizeState(d) {
  if (!isObj(d)) d = defaults();
  ["students", "courses", "notices", "payments", "messages", "quizzes", "quizResults", "coupons", "progress", "games", "robots", "robotVoices"].forEach((k) => { if (!Array.isArray(d[k])) d[k] = []; });
  if (!isObj(d.numbers)) d.numbers = { bkash: "", nagad: "" };
  if (!d.adminUser) d.adminUser = "BILLU";
  if (!isHex64(d.adminPassHash) && !String(d.adminPassHash || "").startsWith("fb_")) d.adminPassHash = DEFAULT_ADMIN_HASH;
  if (!Array.isArray(d.admins)) d.admins = [];
  d.admins = d.admins.filter((a) => isObj(a) && a.username && (isHex64(a.passHash) || String(a.passHash || "").startsWith("fb_")));
  if (!THEMES.includes(d.theme)) d.theme = "violet";
  d.admins.forEach((a) => { if (!a.owner) a.permissions = cleanPerms(a.permissions); });
  if (!d.admins.some((a) => a.owner)) {
    // Purono single-admin field-ke admins list-e niye asho, jate login age-er moto-i cholte thake.
    const existing = d.admins.find((a) => String(a.username).toLowerCase() === String(d.adminUser).toLowerCase());
    if (existing) existing.owner = true;
    else d.admins.unshift({ id: "owner", username: d.adminUser, passHash: d.adminPassHash, name: "Admin", owner: true, created: new Date().toISOString() });
  }
  if (!Number.isFinite(d.rev)) d.rev = 1;
  d.notices.forEach((n) => { if (!n.id) n.id = uid(); });
  SHARED.forEach((k) => d[k].forEach((x) => { if (!Number.isFinite(x._rev)) x._rev = 0; }));
  return d;
}
let state, sessions = {}, dbh, bucket;

// Sob MongoDB write ek-ek kore line-e hoy, jate order na bhange.
let chain = Promise.resolve();
function enqueue(fn) {
  chain = chain.then(fn).catch((e) => console.error("MongoDB write failed:", e.message));
  return chain;
}

// Prottek dhoroner data nijer collection-e: ekta item = ekta document (_id = item.id).
const COLS = ["students", "courses", "notices", "payments", "messages", "quizzes", "quizResults", "coupons", "progress", "admins", "games", "robots", "robotVoices"];
const lastSaved = {};      // collection -> Map(id -> json)  (last DB-te ja likha ache)
let lastSettings = "";

function snapshot() {
  const snap = {};
  for (const name of COLS) {
    const m = new Map();
    state[name].forEach((item, i) => {
      if (!item.id || m.has(String(item.id))) item.id = uid();
      const doc = JSON.parse(JSON.stringify(item));
      doc._id = String(item.id); doc._order = i;
      m.set(doc._id, { doc, js: JSON.stringify(doc) });
    });
    snap[name] = m;
  }
  const settings = { _id: "main", rev: state.rev, numbers: state.numbers, theme: state.theme, siteBg: state.siteBg };
  return { snap, settings, settingsJs: JSON.stringify(settings) };
}
async function writeSnapshot({ snap, settings, settingsJs }) {
  for (const name of COLS) {
    const prev = lastSaved[name] || new Map();
    const ops = [];
    for (const [id, v] of snap[name]) if (prev.get(id) !== v.js) ops.push({ replaceOne: { filter: { _id: id }, replacement: v.doc, upsert: true } });
    for (const id of prev.keys()) if (!snap[name].has(id)) ops.push({ deleteOne: { filter: { _id: id } } });
    if (ops.length) await dbh.collection(name).bulkWrite(ops, { ordered: false });
    lastSaved[name] = new Map([...snap[name]].map(([id, v]) => [id, v.js]));
  }
  if (settingsJs !== lastSettings) {
    await dbh.collection("settings").replaceOne({ _id: "main" }, { ...settings, updated: new Date() }, { upsert: true });
    lastSettings = settingsJs;
  }
}
let soonTimer = null;
function saveStateSoon() {            // progress-er moto bar bar hoy emon change: kichukkhon pore ekbar likho
  if (soonTimer) return;
  soonTimer = setTimeout(() => { soonTimer = null; saveState(); }, 4000);
}
function saveState() {
  const snap = snapshot();                      // ekhoni-r obostha dhore rakho
  return enqueue(() => writeSnapshot(snap));
}
async function loadFromCollections() {
  const st = await dbh.collection("settings").findOne({ _id: "main" });
  const d = { rev: st.rev, adminUser: st?.adminUser, adminPassHash: st?.adminPassHash, numbers: st?.numbers, theme: st?.theme, siteBg: st?.siteBg || "" };
  for (const name of COLS) {
    const docs = await dbh.collection(name).find({}).sort({ _order: 1 }).toArray();
    d[name] = docs.map(({ _id, _order, ...item }) => item);
  }
  return d;
}

/* ---------- sessions (disk-e save, restart-e thake) ---------- */
let sessTimer = null;
function flushSessions() {
  if (sessTimer) { clearTimeout(sessTimer); sessTimer = null; }
  const json = JSON.stringify(sessions);
  return enqueue(() => dbh.collection("sessions").replaceOne({ _id: "all" }, { _id: "all", json, updated: new Date() }, { upsert: true }));
}
function saveSessions() {           // chhoto change (expiry barano, revoke) – ektu pore likho
  if (sessTimer) return;
  sessTimer = setTimeout(flushSessions, 300);
}
async function newSession(role, studentId, adminId, meta) {
  const token = crypto.randomBytes(32).toString("hex");
  sessions[sha256(token)] = { role, studentId: studentId || null, adminId: adminId || null, exp: Date.now() + SESSION_MS, ip: meta ? meta.ip : "", ua: meta ? meta.ua : "", at: Date.now(), last: Date.now() };
  await flushSessions();            // notun login sathe sathe DB-te
  return token;
}
function currentAdmin(sess) { return sess?.adminId ? state.admins.find((a) => a.id === sess.adminId) || null : null; }
for (const sig of ["SIGTERM", "SIGINT"]) process.on(sig, async () => { if (ready) { if (soonTimer) { clearTimeout(soonTimer); soonTimer = null; await saveState(); } await flushSessions(); } process.exit(0); });
function getSession(req) {
  const m = /^Bearer ([a-f0-9]{64})$/.exec(req.headers.authorization || "");
  if (!m) return null;
  const key = sha256(m[1]);
  const s = sessions[key];
  if (!s) return null;
  if (s.exp < Date.now()) { delete sessions[key]; saveSessions(); return null; }
  if (s.role === "student" && !state.students.some((x) => x.id === s.studentId)) { delete sessions[key]; saveSessions(); return null; }
  if (s.exp - Date.now() < SESSION_MS / 2) { s.exp = Date.now() + SESSION_MS; saveSessions(); }
  if (Date.now() - (s.last || 0) > 60000) s.last = Date.now();       // shesh kokhon online chhilo
  return { key, role: s.role, studentId: s.studentId, adminId: s.adminId };
}
const replacedKeys = new Map();     // session key -> { why, t }  (kon karone logout hoyeche)
function revokeStudent(studentId, why) {
  let changed = false;
  for (const k of Object.keys(sessions)) {
    const x = sessions[k];
    if (x.role === "student" && x.studentId === studentId) { delete sessions[k]; replacedKeys.set(k, { why, t: Date.now() }); changed = true; }
  }
  while (replacedKeys.size > 5000) replacedKeys.delete(replacedKeys.keys().next().value);
  if (changed) saveSessions();
}
function sessionBody(req) {          // 401 body: logout-er karon sho
  const m = /^Bearer ([a-f0-9]{64})$/.exec(req.headers.authorization || "");
  const r = m && replacedKeys.get(sha256(m[1]));
  return r ? { error: "session", reason: r.why } : { error: "session" };
}
function revokeWhere(fn) {
  let changed = false;
  for (const k of Object.keys(sessions)) if (fn(sessions[k], k)) { delete sessions[k]; changed = true; }
  if (changed) saveSessions();
}
setInterval(() => revokeWhere((s) => s.exp < Date.now()), 3600 * 1000).unref();

/* ---------- brute-force limiter ---------- */
const fails = new Map();
const WINDOW = 15 * 60 * 1000;
const limited = (k, max = 8) => { const f = fails.get(k); if (!f) return false; if (Date.now() - f.t > WINDOW) { fails.delete(k); return false; } return f.n >= max; };
const addFail = (k) => { const f = fails.get(k); if (!f || Date.now() - f.t > WINDOW) fails.set(k, { n: 1, t: Date.now() }); else f.n++; };
setInterval(() => { for (const [k, f] of fails) if (Date.now() - f.t > WINDOW) fails.delete(k); }, WINDOW).unref();
function clientIp(req) {
  if (TRUST_PROXY) { const x = String(req.headers["x-forwarded-for"] || "").split(",")[0].trim(); if (x) return x; }
  return req.socket.remoteAddress || "unknown";
}

/* ---------- passwords ---------- */
async function hashPin(pin) {
  const salt = crypto.randomBytes(16);
  const bits = await pbkdf2(pin, salt, 600000, 32, "sha256");
  return `pbkdf2$600000$${salt.toString("hex")}$${bits.toString("hex")}`;
}
async function verifyPin(email, stored, pin) {
  if (typeof stored === "string" && stored.startsWith("pbkdf2$")) {
    const [, iter, saltHex, expected] = stored.split("$");
    const n = Number(iter);
    if (!n || n > 2000000 || !/^[a-f0-9]+$/.test(saltHex || "")) return false;
    const bits = await pbkdf2(pin, Buffer.from(saltHex, "hex"), n, 32, "sha256");
    return safeEq(bits.toString("hex"), expected || "");
  }
  const legacy = String(stored || "").startsWith("legacy$") ? String(stored).slice(7) : String(stored || "");
  return safeEq(legacy, sha256(email + "::" + pin));
}
function verifyPass(stored, p) {
  for (const cand of new Set([p, p.trim()])) {
    if (!cand) continue;
    if (safeEq(sha256(cand), stored)) return cand;
    if (String(stored).startsWith("fb_") && safeEq(stored, "fb_" + cand)) return cand;
  }
  return null;
}
function findAdmin(username) {
  const u = String(username || "").trim().toLowerCase();
  return state.admins.find((a) => String(a.username).toLowerCase() === u) || null;
}
const PERM_KEYS = ["courses", "quizzes", "notices", "coupons", "settings", "students", "payments", "messages"];
function cleanPerms(p) {
  const out = {};
  for (const k of PERM_KEYS) out[k] = isObj(p) ? !!p[k] : false;
  return out;
}
function pubAdmin(a) { return { id: a.id, username: a.username, name: a.name || a.username, owner: !!a.owner, permissions: a.owner ? null : cleanPerms(a.permissions) }; }
function adminPerms(sess) {
  const a = currentAdmin(sess);
  return a && !a.owner ? cleanPerms(a.permissions) : null;   // null = full access (owner / purono session)
}
const THEMES = ["violet", "red", "ocean", "emerald", "rose", "sunset", "slate", "glass"];

/* ---------- media (base64 video -> file) ---------- */
const EXT = { "video/mp4": "mp4", "video/webm": "webm", "video/ogg": "ogv", "video/quicktime": "mov", "video/x-matroska": "mkv",
  "application/pdf": "pdf", "image/png": "png", "image/jpeg": "jpg", "image/gif": "gif", "image/webp": "webp",
  "audio/mpeg": "mp3", "audio/mp3": "mp3", "audio/wav": "wav", "audio/x-wav": "wav", "audio/ogg": "ogg", "audio/webm": "weba", "audio/mp4": "m4a", "audio/aac": "aac", "audio/x-m4a": "m4a" };
const MIME = { mp4: "video/mp4", webm: "video/webm", ogv: "video/ogg", mov: "video/quicktime", mkv: "video/x-matroska",
  pdf: "application/pdf", png: "image/png", jpg: "image/jpeg", gif: "image/gif", webp: "image/webp",
  mp3: "audio/mpeg", wav: "audio/wav", ogg: "audio/ogg", weba: "audio/webm", m4a: "audio/mp4", aac: "audio/aac" };
async function externalize(v) {
  if (typeof v !== "string" || !v.startsWith("data:")) return v;
  const m = /^data:([\w.+-]+\/[\w.+-]+)(?:;[^,]*)?;base64,/i.exec(v);
  if (!m) return v;
  const type = m[1].toLowerCase();
  const ext = EXT[type] || (type.startsWith("video/") ? "mp4" : null);
  if (!ext) return v;
  const buf = Buffer.from(v.slice(m[0].length), "base64");
  const name = sha256(buf).slice(0, 32) + "." + ext;
  const exists = await bucket.find({ filename: name }).limit(1).hasNext();
  if (!exists) {
    await new Promise((ok, fail) => {
      const up = bucket.openUploadStream(name, { contentType: type });
      up.on("error", fail); up.on("finish", ok); up.end(buf);
    });
  }
  return "/media/" + name;
}
async function walkMedia(node) {
  if (typeof node === "string") return externalize(node);
  if (Array.isArray(node)) { const out = []; for (const x of node) out.push(await walkMedia(x)); return out; }
  if (isObj(node)) { for (const k of Object.keys(node)) node[k] = await walkMedia(node[k]); return node; }
  return node;
}

/* ---------- views ---------- */
/* ---------- coupons ---------- */
function cleanCoupon(c) {
  const code = String(c.code || "").toUpperCase().replace(/[^A-Z0-9_-]/g, "").slice(0, 30);
  if (!code) return null;
  const type = c.type === "fixed" ? "fixed" : "percent";
  let value = Math.max(0, Number(c.value) || 0);
  if (type === "percent") value = Math.min(100, value);
  return { id: typeof c.id === "string" && c.id ? c.id.slice(0, 64) : uid(), code, type, value, courseId: str(c.courseId, 64),
    maxUses: Math.max(0, Math.floor(Number(c.maxUses) || 0)), expires: str(c.expires, 40), active: c.active !== false, created: str(c.created, 40) };
}
function checkCoupon(codeRaw, course, studentId) {
  const code = String(codeRaw || "").trim().toUpperCase();
  const c = state.coupons.find((x) => x.code === code);
  if (!c || !c.active) return { ok: false, error: "invalid" };
  if (c.expires) { const t = new Date(c.expires).getTime(); if (Number.isFinite(t) && t + 86400000 < Date.now()) return { ok: false, error: "expired" }; }
  if (c.courseId && c.courseId !== course.id) return { ok: false, error: "not_for_course" };
  let total = 0, mine = 0;
  for (const p of state.payments) if (p.couponCode === code && p.status !== "Rejected") { total++; if (p.studentId === studentId) mine++; }
  if (mine > 0) return { ok: false, error: "used" };
  if (c.maxUses > 0 && total >= c.maxUses) return { ok: false, error: "limit" };
  const price = Math.max(0, Number(course.price) || 0);
  const discount = c.type === "fixed" ? Math.min(price, c.value) : Math.round((price * c.value) / 100);
  return { ok: true, code, discount, price, final: Math.max(0, price - discount) };
}

function viewFor(role, me) {
  if (role === "admin") {
    const { adminPassHash, ...rest } = state;   // ekta purono field, r kono hash client-ke pathano hoy na
    return { ...rest, admins: state.admins.map(pubAdmin), theme: state.theme };
  }
  const lockCopy = (c) => { const x = JSON.parse(JSON.stringify(c)); x.materials = arr(x.materials).map((m) => (m.locked || (me && arr(m.lockedFor).includes(me.id)) ? { id: m.id, type: m.type, title: m.title, locked: true, url: "", desc: "" } : (delete m.lockedFor, m))); return x; };
  const approved = new Set(me ? state.payments.filter((p) => p.studentId === me.id && p.status === "Approved").map((p) => p.courseId) : []);
  for (const c of state.courses) if (c.isCombo && approved.has(c.id)) arr(c.comboIds).forEach((id) => approved.add(id));   // kombo kinle bhetorer course-o khola
  const draftIds = new Set(state.courses.filter((c) => c.draft === true).map((c) => c.id));   // draft course student-ke pathano hoy na
  const courses = state.courses.filter((c) => c.draft !== true).map((c) => {
    if (Number(c.price) <= 0 || approved.has(c.id)) return arr(c.materials).some((m) => m.locked || arr(m.lockedFor).length) ? lockCopy(c) : c;
    const copy = JSON.parse(JSON.stringify(c)); // lock kora course-er paid class-er source pathano hoy na
    arr(copy.chapters).forEach((ch) => arr(ch.classes).forEach((cl) => { if (!cl.isFree) { cl.videoSource = ""; cl.pdfs = []; } }));
    copy.materials = [];                       // course kena na thakle material dekha jay na
    return copy;
  });
  const mine = (k) => (me ? state[k].filter((x) => x.studentId === me.id) : []);
  return {
    adminUser: "", hiddenRobots: arr(state.hiddenRobots), robotVoices: arr(state.robotVoices), courses, notices: state.notices, quizzes: state.quizzes.filter((q) => !draftIds.has(q.courseId)), games: state.games.filter((g) => g.draft !== true), robots: state.robots, numbers: state.numbers, siteBg: state.siteBg || "", theme: state.theme,
    students: me ? [pubStudent(me)] : [], payments: mine("payments"), messages: state.messages.filter((m) => (m.toAll ? m.from === "admin" : me && m.studentId === me.id)).map((m) => (m.toAll && (!me || m.studentId !== me.id) ? { ...m, email: "" } : m)), quizResults: mine("quizResults"), progress: mine("progress")
  };
}
const pubStudent = (s) => ({ id: s.id, name: s.name, email: s.email, joined: s.joined, emailVerified: s.emailVerified === true });

/* ---------- admin state merge ---------- */
function mergeShared(serverList, clientList, baseRev, newRev, replace) {
  const byId = new Map(serverList.map((x) => [x.id, x]));
  const seen = new Set(), out = [];
  for (const it of clientList) {
    if (!isObj(it) || typeof it.id !== "string" || seen.has(it.id)) continue;
    seen.add(it.id);
    const prev = byId.get(it.id);
    it._rev = prev ? prev._rev : newRev;
    if (prev && prev.seenS && !it.seenS) it.seenS = prev.seenS;   // student "dekhechi" chinho admin-er purono copy-te harabe na
    out.push(it);
  }
  // admin-er load-er por je notun item (student-er) ashche, seta rekhe dao
  if (!replace) for (const s of serverList) if (!seen.has(s.id) && s._rev > baseRev) out.push(s);
  return out;
}
/* ---------- game set (12 dhoroner game) ---------- */
const GAME_MIN = { match: 4, speed: 5, hangman: 3, scramble: 4, tf: 6, fill: 5, order: 2, sort: 6, flash: 4, ladder: 8, wsearch: 4, typing: 5 };
const MCQ_TYPES = ["speed", "fill", "ladder"];
const TF_TRUE = /^(true|t|yes|y|ঠিক|সত্য|সঠিক|হ্যাঁ|হ্যা)$/i, TF_FALSE = /^(false|f|no|n|ভুল|মিথ্যা|না)$/i;
function gameItem(type, x, strict) {
  if (!isObj(x)) return null;
  if (type === "match" || type === "flash") {
    const a = str(x.a || x.term, 120).trim(), b = str(x.b || x.meaning, 200).trim();
    return a && b ? { key: a.toLowerCase(), item: { a, b } } : null;
  }
  if (type === "hangman" || type === "scramble" || type === "wsearch") {
    const word = str(x.word, 40).toUpperCase().replace(/[^A-Z]/g, ""), max = type === "hangman" ? 20 : 12;
    return word.length >= 3 && word.length <= max ? { key: word, item: { word, hint: str(x.hint, 160).trim() } } : null;
  }
  if (MCQ_TYPES.includes(type)) {
    const q = str(x.q || x.question, 300).trim(), options = arr(x.options).slice(0, 4).map((o) => str(o, 150).trim()), correct = Number(x.correct);
    if (q.length < 5 || options.length < 2 || options.some((o) => !o) || !Number.isInteger(correct) || correct < 0 || correct >= options.length) return null;
    if (strict) {
      if (options.length !== 4 || new Set(options).size !== 4) return null;
      const items = options.map((t, i) => ({ t, ok: i === correct })); shuffleInPlace(items);      // AI proay prothom option-ei uttor rakhe
      return { key: q, item: { q, options: items.map((i) => i.t), correct: items.findIndex((i) => i.ok), explanation: str(x.explanation, 300).trim() } };
    }
    return { key: q, item: { q, options, correct } };
  }
  if (type === "tf") {
    const s = str(x.s || x.statement || x.q, 300).trim(); let ok = x.ok !== undefined ? x.ok : x.answer;
    if (typeof ok === "string") ok = TF_TRUE.test(ok.trim()) ? true : TF_FALSE.test(ok.trim()) ? false : null;
    return s.length >= 5 && typeof ok === "boolean" ? { key: s, item: { s, ok, why: str(x.why || x.explanation, 200).trim() } } : null;
  }
  if (type === "order") {
    const q = str(x.q || x.title, 200).trim(), steps = arr(x.steps).map((t) => str(t, 120).trim()).filter(Boolean);
    return q && steps.length >= 3 && steps.length <= 6 && new Set(steps).size === steps.length ? { key: q, item: { q, steps } } : null;
  }
  if (type === "sort") {
    const t = str(x.t || x.item, 80).trim(), cat = str(x.cat || x.category, 40).trim();
    return t && cat ? { key: t.toLowerCase(), item: { t, cat } } : null;
  }
  if (type === "typing") {
    const q = str(x.q || x.question, 300).trim();
    const answers = arr(x.answers || (x.answer ? String(x.answer).split("/") : [])).map((a) => str(a, 80).trim()).filter(Boolean).slice(0, 4);
    return q.length >= 3 && answers.length ? { key: q, item: { q, answers, hint: str(x.hint, 120).trim() } } : null;
  }
  return null;
}
function finalizeGameItems(type, items) {                 // sort: 2-3 bibhag, protitite kompokkhe 2ti
  if (type !== "sort") return items;
  const cnt = {}; items.forEach((i) => { cnt[i.cat] = (cnt[i.cat] || 0) + 1; });
  const cats = Object.keys(cnt).filter((c) => cnt[c] >= 2).sort((a, b) => cnt[b] - cnt[a]).slice(0, 3);
  return cats.length >= 2 ? items.filter((i) => cats.includes(i.cat)) : [];
}
function cleanEmbed(v) { const e = str(v, 2000).trim(); return /^(https?:\/\/|\/media\/)/i.test(e) ? e.slice(0, 500) : ""; }
function cleanMedia(m) {
  if (!isObj(m)) return null;
  const yt = str(m.yt, 300).trim(), pdf = str(m.pdf, 2000).trim(), o = {};
  if (/^https?:\/\/(www\.|m\.)?(youtube\.com|youtu\.be)\//i.test(yt)) o.yt = yt;
  if (/^https?:\/\//i.test(pdf)) o.pdf = pdf;
  return o.yt || o.pdf ? o : null;
}
function cleanGame(g) {
  if (!GAME_MIN[g.type]) return null;
  const out = { id: str(g.id, 64) || uid(), type: g.type, title: str(g.title, 120).trim(), draft: g.draft === true, items: [] };
  if (!out.title) return null;
  const em = cleanEmbed(g.embed); if (em) out.embed = em;
  const gcid = str(g.courseId, 64); if (gcid) out.courseId = gcid;   // কোন কোর্সের গেম
  const seen = new Set();
  for (const x of arr(g.items).slice(0, 300)) { const r = gameItem(g.type, x, false); if (r && !seen.has(r.key)) { seen.add(r.key); out.items.push(r.item); } }
  out.items = finalizeGameItems(g.type, out.items);
  return out.items.length >= GAME_MIN[g.type] ? out : null;
}

/* ---------- course material (link / pdf / book / note) + robot ---------- */
const MAT_TYPES = ["link", "pdf", "book", "note", "other"];
function cleanMaterials(list) {
  const seen = new Set(), out = [];
  for (const m of arr(list).slice(0, 100)) {
    if (!isObj(m)) continue;
    const type = MAT_TYPES.includes(m.type) ? m.type : "other";
    const url = str(m.url, 2000).trim();
    const item = { id: str(m.id, 64) || uid(), type, title: str(m.title, 150).trim(), desc: str(m.desc, type === "note" ? 4000 : 500).trim(), url: /^(https?:\/\/|\/media\/)/i.test(url) ? url : "" };
    if (!item.title || (type !== "note" && !item.url) || seen.has(item.id)) continue;
    if (m.locked === true) item.locked = true;
    const lf = arr(m.lockedFor).map((x) => str(x, 64)).filter(Boolean).slice(0, 3000); if (lf.length) item.lockedFor = lf;
    seen.add(item.id); out.push(item);
  }
  return out;
}
function cleanRobot(r) {
  const img = str(r.img, 2000).trim();
  const out = { id: str(r.id, 64) || uid(), name: str(r.name, 40).trim(), img: /^(https:\/\/|\/media\/)/i.test(img) ? img : "", msgs: arr(r.msgs).map((x) => str(x, 120).trim()).filter(Boolean).slice(0, 12) };
  return out.name && out.img ? out : null;
}

/* ---------- login-er itihash: kon device / IP / kothai theke ---------- */
let loginLog = [];                     // sobcheye notun sheshe
const LOG_MAX = 3000;
let logTimer = null;
function saveLoginLog() {
  if (logTimer) return;
  logTimer = setTimeout(() => { logTimer = null; const json = JSON.stringify(loginLog); enqueue(() => dbh.collection("app").replaceOne({ _id: "loginlog" }, { _id: "loginlog", json, updated: new Date() }, { upsert: true })).catch(() => {}); }, 2000);
}
function devName(ua) {
  ua = String(ua || "");
  const os = /Android/i.test(ua) ? "Android" : /iPhone|iPad|iPod/i.test(ua) ? "iPhone/iPad" : /Windows/i.test(ua) ? "Windows" : /Mac OS X|Macintosh/i.test(ua) ? "Mac" : /Linux/i.test(ua) ? "Linux" : "";
  const br = /SamsungBrowser/i.test(ua) ? "Samsung Browser" : /Edg\//i.test(ua) ? "Edge" : /OPR\/|Opera/i.test(ua) ? "Opera" : /Firefox|FxiOS/i.test(ua) ? "Firefox" : /CriOS|Chrome\//i.test(ua) ? "Chrome" : /Safari\//i.test(ua) ? "Safari" : "";
  return [br, os].filter(Boolean).join(" · ") || "অজানা ডিভাইস";
}
const reqMeta = (req) => ({ ip: clientIp(req), ua: str(req.headers["user-agent"], 300) });
const geoCache = new Map();
const isPrivateIp = (ip) => /^(127\.|10\.|192\.168\.|172\.(1[6-9]|2\d|3[01])\.|::1$|fc|fd|unknown)/i.test(ip) || !ip;
function getJsonHttps(url, timeoutMs) {
  return new Promise((resolve, reject) => {
    const u = new URL(url);
    const rq = https.request({ hostname: u.hostname, path: u.pathname + u.search, method: "GET", timeout: timeoutMs || 4000, headers: { Accept: "application/json" } }, (r) => {
      const ch = []; r.on("data", (c) => ch.push(c)); r.on("end", () => { try { resolve(JSON.parse(Buffer.concat(ch).toString("utf8"))); } catch (e) { reject(e); } });
    });
    rq.on("timeout", () => rq.destroy(new Error("geo_timeout"))); rq.on("error", reject); rq.end();
  });
}
async function lookupGeo(ip) {
  if (process.env.GEO_LOOKUP === "0") return null;
  if (isPrivateIp(ip)) return { place: "লোকাল/প্রাইভেট নেটওয়ার্ক", isp: "" };
  if (geoCache.has(ip)) return geoCache.get(ip);
  try {
    const j = await getJsonHttps("https://ipwho.is/" + encodeURIComponent(ip) + "?fields=success,country,region,city,connection", 4000);
    const g = j && j.success ? { place: [j.city, j.region, j.country].filter(Boolean).filter((v, i, a) => a.indexOf(v) === i).join(", "), isp: str(j.connection && (j.connection.isp || j.connection.org), 80) } : null;
    if (g) { geoCache.set(ip, g); if (geoCache.size > 2000) geoCache.delete(geoCache.keys().next().value); }
    return g;
  } catch { return null; }
}
function activeSessions(studentId) {
  return Object.values(sessions).filter((x) => x.role === "student" && x.studentId === studentId && x.exp > Date.now());
}
/* ডেটাবেস হালকা রাখতে পুরোনো জিনিস নিজে-নিজে মুছে যায় */
async function pruneOldData() {
  try {
    const now = Date.now(), d45 = now - 45 * 864e5, d30 = now - 30 * 864e5;
    const before = state.messages.length + state.payments.length + state.quizResults.length;
    state.messages = state.messages.filter((m) => { const t = Date.parse(m.date || ""); return !t || t >= d45; });                    // ৪৫ দিনের পুরোনো মেসেজ
    state.payments = state.payments.filter((p) => { if (p.status !== "Rejected") return true; const t = Date.parse(p.date || ""); return !t || t >= d30; });   // ৩০ দিনের পুরোনো বাতিল পেমেন্ট
    const seen = new Map(), keep = [];
    for (let i = state.quizResults.length - 1; i >= 0; i--) { const r = state.quizResults[i], k = r.studentId + "|" + r.quizId, n = (seen.get(k) || 0) + 1; seen.set(k, n); if (n <= 3) keep.push(r); }   // প্রতি কুইজে শেষ ৩টি ফল
    state.quizResults = keep.reverse();
    if (state.messages.length + state.payments.length + state.quizResults.length !== before) { state.rev += 1; await saveState(); console.log("pruneOldData: পুরোনো ডেটা মুছেছে"); }
  } catch (e) { console.error("prune", e.message); }
}
setTimeout(pruneOldData, 20000); setInterval(pruneOldData, 24 * 3600 * 1000).unref();
const LOG_KEEP_MS = 7 * 864e5;   // লগইন ইতিহাস ৭ দিন পর নিজে-নিজে মুছে যাবে
function purgeLoginLog() {
  const cut = Date.now() - LOG_KEEP_MS, n = loginLog.length;
  loginLog = loginLog.filter((e) => e.at >= cut);
  if (loginLog.length !== n) saveLoginLog();
}
setInterval(purgeLoginLog, 60 * 60 * 1000).unref();
function recordLogin(student, meta, via) {
  const old = activeSessions(student.id).sort((a, b) => (b.last || b.at || 0) - (a.last || a.at || 0))[0];
  const entry = { id: uid(), sid: student.id, at: Date.now(), ip: meta.ip, dev: devName(meta.ua), via, geo: null,
    kicked: old ? { ip: old.ip || "", dev: devName(old.ua), at: old.last || old.at || 0 } : null };
  loginLog.push(entry);
  if (loginLog.length > LOG_MAX) loginLog = loginLog.slice(-LOG_MAX);
  saveLoginLog();
  lookupGeo(meta.ip).then((g) => { if (g) { entry.geo = g; saveLoginLog(); } }).catch(() => {});
  return entry;
}

async function applyAdminState(inc, baseRev, replace, sess) {
  const perms = adminPerms(sess);                 // null = full access (owner / purono session)
  const can = (key) => !perms || perms[key];
  const newRev = state.rev + 1;
  const oldNoticeIds = new Set(state.notices.map((n) => n.id)), oldMsg = new Map(state.messages.map((m) => [m.id, m.reply || ""]));

  if (can("courses")) {
    state.courses = (await walkMedia(arr(inc.courses).filter(isObj))).map((c) => { c.materials = cleanMaterials(c.materials); c.robotId = str(c.robotId, 64); c.category = str(c.category, 40).trim(); c.subject = str(c.subject, 40).trim(); c.subjects = arr(c.subjects).map((x) => str(x, 40).trim()).filter(Boolean).slice(0, 80); c.tag = ["new", "popular", "none"].includes(c.tag) ? c.tag : ""; c.featured = c.featured === true; c.isCombo = c.isCombo === true; c.comboIds = c.isCombo ? arr(c.comboIds).map((x) => str(x, 64)).filter(Boolean).slice(0, 40) : []; return c; });   // async kaj age, tarpor sob sync
    state.robots = (await walkMedia(arr(inc.robots).filter(isObj))).slice(0, 30).map(cleanRobot).filter(Boolean);
    state.robotVoices = (await walkMedia(arr(inc.robotVoices).filter(isObj).slice(0, 60))).map((v) => ({ id: str(v.id, 64) || uid(), robotId: str(v.robotId, 64), name: str(v.name, 60), url: /^\/media\//.test(str(v.url, 300)) ? str(v.url, 300) : "" })).filter((v) => v.robotId && v.url).slice(0, 60);
    state.hiddenRobots = arr(inc.hiddenRobots).map((x) => str(x, 40)).filter(Boolean).slice(0, 60);
  }
  if (can("notices")) state.notices = arr(inc.notices).filter(isObj).map((n) => { if (!n.id) n.id = uid(); return n; });
  if (can("quizzes")) state.quizzes = (await walkMedia(arr(inc.quizzes).filter(isObj))).map((q) => { q.media = cleanMedia(q.media); q.embed = cleanEmbed(q.embed); return q; });
  if (can("quizzes")) state.games = (await walkMedia(arr(inc.games).filter(isObj).slice(0, 200))).map(cleanGame).filter(Boolean);   // gem set-o "quizzes" permission-e
  if (can("payments") && isObj(inc.numbers)) state.numbers = { bkash: str(inc.numbers.bkash, 40), nagad: str(inc.numbers.nagad, 40) };
  if (can("settings") && THEMES.includes(inc.theme)) state.theme = inc.theme;
  if (can("settings") && typeof inc.siteBg === "string" && (inc.siteBg === "" || (inc.siteBg.length < 900000 && /^data:image\/jpeg;base64,[A-Za-z0-9+\/=]+$/.test(inc.siteBg)))) state.siteBg = inc.siteBg;
  if (typeof inc.adminUser === "string" && inc.adminUser.trim()) state.adminUser = inc.adminUser.trim().slice(0, 100);

  if (can("coupons")) {
    const seenCodes = new Set();
    state.coupons = arr(inc.coupons).filter(isObj).map(cleanCoupon).filter((c) => c && !seenCodes.has(c.code) && seenCodes.add(c.code));
  }

  const oldStudents = state.students;
  const oldPin = new Map(oldStudents.map((s) => [s.id, s.pinHash]));
  for (const k of SHARED) {
    const permKey = k === "quizResults" ? "quizzes" : k;   // quiz result shudhu "quizzes" permission diye-i bodlay
    if (can(permKey)) state[k] = mergeShared(state[k], arr(inc[k]), baseRev, newRev, replace);
  }
  state.students.forEach((s) => { if (oldPin.has(s.id)) s.pinHash = oldPin.get(s.id); });   // pinHash shudhu server-er endpoint-e bodlay

  const nowById = new Map(state.students.map((s) => [s.id, s]));
  const gone = new Set();
  for (const o of oldStudents) { const n = nowById.get(o.id); if (!n || n.pinHash !== o.pinHash) gone.add(o.id); }
  if (gone.size) revokeWhere((s) => s.role === "student" && gone.has(s.studentId));
  state.progress = state.progress.filter((p) => nowById.has(p.studentId));
  state.notices.filter((n) => !oldNoticeIds.has(n.id)).forEach((n) => pushSend({}, { title: "📢 " + str(n.title, 80), body: str(n.body, 140), url: "/" }));
  state.messages.forEach((m) => { if (!m.studentId) return; const isNew = !oldMsg.has(m.id), replied = m.reply && m.reply !== oldMsg.get(m.id); if (isNew || replied) pushSend({ studentId: m.studentId }, { title: replied ? "💬 অ্যাডমিনের উত্তর" : "💬 নতুন মেসেজ", body: str(replied ? m.reply : m.message, 140), url: "/" }); });   // chole jawa student-er progress muchhe dao
  state.rev = newRev;
  await saveState();
}

/* ---------- HTTP ---------- */
function json(res, status, obj) {
  const raw = Buffer.from(JSON.stringify(obj));
  const h = { "Content-Type": "application/json; charset=utf-8", "Cache-Control": "no-store", "X-Content-Type-Options": "nosniff", "Vary": "Accept-Encoding" };
  let body = raw;
  const ae = String((res.req && res.req.headers["accept-encoding"]) || "");
  if (raw.length > 1024 && /\bgzip\b/.test(ae)) { body = require("zlib").gzipSync(raw, { level: 5 }); h["Content-Encoding"] = "gzip"; }   // API উত্তর ছোট হয়ে যায়
  h["Content-Length"] = body.length;
  res.writeHead(status, h);
  res.end(body);
}
function readJson(req) {
  return new Promise((resolve, reject) => {
    const fail = (status) => { const e = new Error("request error"); e.status = status; return e; };
    if (Number(req.headers["content-length"] || 0) > MAX_BODY) { req.resume(); return reject(fail(413)); }
    const chunks = []; let size = 0, big = false;
    req.on("data", (c) => { size += c.length; if (size > MAX_BODY) big = true; else chunks.push(c); });
    req.on("end", () => {
      if (big) return reject(fail(413));
      try { resolve(JSON.parse(Buffer.concat(chunks).toString("utf8") || "{}")); } catch { reject(fail(400)); }
    });
    req.on("error", reject);
  });
}
const zlib = require("zlib");
let indexCache = { key: "", raw: null, gz: null, br: null, etag: "" };
function serveIndex(req, res) {
  fs.stat(INDEX_FILE, (e0, st) => {
    if (e0) return json(res, 500, { error: "index_missing" });
    const key = st.mtimeMs + ":" + st.size;
    const send = () => {
      const c = indexCache, ae = String(req.headers["accept-encoding"] || "");
      const h = { "Content-Type": "text/html; charset=utf-8", "Cache-Control": "no-cache", "X-Content-Type-Options": "nosniff", "ETag": c.etag, "Vary": "Accept-Encoding" };
      if (req.headers["if-none-match"] === c.etag) { res.writeHead(304, h); return res.end(); }   // বদলায়নি হলে আবার পাঠাবে না
      let body = c.raw;
      if (/\bbr\b/.test(ae)) { h["Content-Encoding"] = "br"; body = c.br; }
      else if (/\bgzip\b/.test(ae)) { h["Content-Encoding"] = "gzip"; body = c.gz; }
      h["Content-Length"] = body.length;
      res.writeHead(200, h); res.end(req.method === "HEAD" ? undefined : body);
    };
    if (indexCache.key === key) return send();
    fs.readFile(INDEX_FILE, (err, buf) => {
      if (err) return json(res, 500, { error: "index_missing" });
      indexCache = { key, raw: buf, gz: zlib.gzipSync(buf, { level: 9 }),
        br: zlib.brotliCompressSync(buf, { params: { [zlib.constants.BROTLI_PARAM_QUALITY]: 9, [zlib.constants.BROTLI_PARAM_SIZE_HINT]: buf.length } }),
        etag: '"' + crypto.createHash("sha1").update(buf).digest("hex").slice(0, 20) + '"' };
      send();
    });
  });
}
async function serveMedia(req, res, p) {
  const name = p.slice(7);
  if (!/^[a-f0-9]{32}\.[a-z0-9]{2,5}$/.test(name)) return json(res, 404, { error: "not_found" });
  const f = await bucket.find({ filename: name }).limit(1).next();
  if (!f) return json(res, 404, { error: "not_found" });
  const size = f.length;
  const headers = { "Content-Type": MIME[name.split(".")[1]] || "application/octet-stream", "Accept-Ranges": "bytes",
    "Cache-Control": "public, max-age=31536000, immutable", "X-Content-Type-Options": "nosniff", "Content-Security-Policy": "sandbox" };
  const m = /^bytes=(\d*)-(\d*)$/.exec(req.headers.range || "");
  let start = 0, end = size - 1, status = 200;
  if (m && (m[1] || m[2])) {
    if (m[1]) { start = Number(m[1]); if (m[2]) end = Math.min(Number(m[2]), end); }
    else { start = Math.max(0, size - Number(m[2])); }
    if (start > end || start >= size) { res.writeHead(416, { "Content-Range": `bytes */${size}` }); return res.end(); }
    status = 206; headers["Content-Range"] = `bytes ${start}-${end}/${size}`;
  }
  headers["Content-Length"] = size === 0 ? 0 : end - start + 1;
  res.writeHead(status, headers);
  if (req.method === "HEAD" || size === 0) return res.end();
  const stream = bucket.openDownloadStream(f._id, { start, end: end + 1 }); // GridFS-e end exclusive
  stream.on("error", () => res.destroy());
  res.on("close", () => stream.destroy());
  stream.pipe(res);
}

/* ---------- thumbnail / image upload ---------- */
const IMG_DATA = /^data:image\/(png|jpeg|webp|gif);base64,[A-Za-z0-9+/=]+$/;
const MAX_IMG_B64 = 12 * 1024 * 1024;    // ~9MB chhobi (frontend age-i chhoto kore pathay)

/* ---------- email (password reset) ----------
 * Render-er free plan-e SMTP bondho, tai HTTP API use kora hoy. Environment variable:
 *   BREVO_API_KEY  (ba)  RESEND_API_KEY
 *   MAIL_FROM      = je email theke mail jabe (Brevo-te verified sender hote hobe)
 *   MAIL_FROM_NAME = (optional) pathanor naam, default "HSC PrepHub"
 */
const MAIL = { brevo: process.env.BREVO_API_KEY || "", resend: process.env.RESEND_API_KEY || "",
  from: process.env.MAIL_FROM || "", name: process.env.MAIL_FROM_NAME || "HSC PrepHub" };
const mailReady = () => !!(MAIL.from && (MAIL.brevo || MAIL.resend));
function postJson(url, headers, body, timeoutMs) {
  return new Promise((resolve, reject) => {
    const u = new URL(url), data = JSON.stringify(body);
    const rq = https.request({ hostname: u.hostname, path: u.pathname + u.search, method: "POST", timeout: timeoutMs || 15000,
      headers: { "Content-Type": "application/json", "Content-Length": Buffer.byteLength(data), ...headers } }, (r) => {
      const ch = []; r.on("data", (c) => ch.push(c));
      r.on("end", () => resolve({ status: r.statusCode, body: Buffer.concat(ch).toString("utf8") }));
    });
    rq.on("timeout", () => rq.destroy(new Error("mail_timeout")));
    rq.on("error", reject);
    rq.end(data);
  });
}
async function sendMail(to, subject, html) {
  let r;
  if (MAIL.brevo) r = await postJson("https://api.brevo.com/v3/smtp/email", { "api-key": MAIL.brevo },
    { sender: { name: MAIL.name, email: MAIL.from }, to: [{ email: to }], subject, htmlContent: html });
  else r = await postJson("https://api.resend.com/emails", { Authorization: "Bearer " + MAIL.resend },
    { from: `${MAIL.name} <${MAIL.from}>`, to: [to], subject, html });
  if (r.status >= 300) throw new Error("mail api " + r.status + " " + r.body.slice(0, 200));
}
const RESET_TTL = 15 * 60 * 1000;
const resets = new Map();    // email -> { hash, exp, tries, sent }   (memory-te; 15 minute-er code)
setInterval(() => { for (const [k, v] of resets) if (v.exp < Date.now()) resets.delete(k); }, 10 * 60 * 1000).unref();
const emailChanges = new Map();   // studentId -> { email, hash, exp, tries, sent }
const signups = new Map();   // email -> { hash, name, exp, tries, sent }
setInterval(() => { for (const [k, v] of signups) if (v.exp < Date.now()) signups.delete(k); }, 10 * 60 * 1000).unref();
const signupMailHtml = (name, code) => `<div style="font-family:Arial,sans-serif;max-width:420px;margin:auto;padding:24px;border:1px solid #e5e7eb;border-radius:16px">
  <h2 style="margin:0 0 8px;color:#4f46e5">${MAIL.name.replace(/[<>&]/g, "")}</h2>
  <p>স্বাগতম ${String(name || "").replace(/[<>&]/g, "")},</p>
  <p>অ্যাকাউন্ট খুলতে আপনার ভেরিফিকেশন কোড:</p>
  <p style="font-size:34px;font-weight:800;letter-spacing:8px;background:#eef2ff;color:#4338ca;padding:14px;border-radius:12px;text-align:center">${code}</p>
  <p style="color:#64748b;font-size:13px">কোডটি ১৫ মিনিট কাজ করবে। আপনি অ্যাকাউন্ট খুলতে না চাইলে এই ইমেইল উপেক্ষা করুন।</p></div>`;
const resetMailHtml = (name, code) => `<div style="font-family:Arial,sans-serif;max-width:420px;margin:auto;padding:24px;border:1px solid #e5e7eb;border-radius:16px">
  <h2 style="margin:0 0 8px;color:#4f46e5">${MAIL.name.replace(/[<>&]/g, "")}</h2>
  <p>হ্যালো ${String(name || "").replace(/[<>&]/g, "")},</p>
  <p>আপনার পাসওয়ার্ড রিসেট কোড:</p>
  <p style="font-size:34px;font-weight:800;letter-spacing:8px;background:#eef2ff;color:#4338ca;padding:14px;border-radius:12px;text-align:center">${code}</p>
  <p style="color:#64748b;font-size:13px">এই কোড ১৫ মিনিট পর্যন্ত কাজ করবে। আপনি রিসেট চাননি? তাহলে এই ইমেইল উপেক্ষা করুন।</p></div>`;

/* ---------- AI quiz (Google Gemini, free tier) ----------
 * Environment variable:
 *   GEMINI_API_KEY = aistudio.google.com/apikey theke free key
 *   GEMINI_MODEL   = (optional) model-er naam. Na dile ekta talika ekta ekta kore try kora hoy.
 */
const GEMINI_KEY = String(process.env.GEMINI_API_KEY || "").trim().replace(/^["']+|["']+$/g, "").trim();
const GEMINI_MODELS = [process.env.GEMINI_MODEL, "gemini-flash-latest", "gemini-3.6-flash", "gemini-flash-lite-latest", "gemini-3.5-flash-lite"].filter(Boolean).filter((m, i, a) => a.indexOf(m) === i);
const aiHits = new Map();   // admin -> [somoy] (ghonta-e sorboccho 12 bar, jate free quota shesh na hoy)
function aiLimited(key, max) {
  const now = Date.now(), list = (aiHits.get(key) || []).filter((t) => now - t < 3600000);
  if (list.length >= (max || 12)) { aiHits.set(key, list); return true; }
  list.push(now); aiHits.set(key, list); return false;
}
async function readMediaBuffer(name, maxBytes) {
  if (!/^[a-f0-9]{32}\.[a-z0-9]{2,5}$/.test(name)) return null;
  const f = await bucket.find({ filename: name }).limit(1).next();
  if (!f || f.length > maxBytes) return null;
  const chunks = []; for await (const c of bucket.openDownloadStream(f._id)) chunks.push(c);
  return Buffer.concat(chunks);
}
function ytNormalize(u) {
  const m = /^https?:\/\/(?:www\.|m\.)?(?:youtube\.com\/(?:watch\?(?:[^#]*&)?v=|embed\/|shorts\/|live\/)|youtu\.be\/)([\w-]{6,15})/.exec(String(u || "").trim());
  return m ? "https://www.youtube.com/watch?v=" + m[1] : null;
}
function shuffleInPlace(a) { for (let i = a.length - 1; i > 0; i--) { const j = crypto.randomInt(0, i + 1); [a[i], a[j]] = [a[j], a[i]]; } return a; }
function parseAiQuestions(text, count) {
  let t = String(text || "").trim().replace(/^```(?:json)?\s*/i, "").replace(/```\s*$/, "").trim();
  let data; try { data = JSON.parse(t); } catch { const m = /\{[\s\S]*\}|\[[\s\S]*\]/.exec(t); if (!m) return []; try { data = JSON.parse(m[0]); } catch { return []; } }
  const list = Array.isArray(data) ? data : arr(data && data.questions);
  const seen = new Set(), out = [];
  for (const x of list) {
    if (!isObj(x)) continue;
    const q = str(x.q || x.question, 300).trim();
    let options = arr(x.options).map((o) => str(o, 150).trim());
    const correct = Number(x.correct);
    if (q.length < 5 || options.length !== 4 || options.some((o) => !o) || new Set(options).size !== 4) continue;
    if (!Number.isInteger(correct) || correct < 0 || correct > 3 || seen.has(q)) continue;
    seen.add(q);
    const items = options.map((t, i) => ({ t, ok: i === correct }));
    shuffleInPlace(items);                      // AI proay prothom/dwitiyo option-ei uttor rakhe, tai ghure deya hoy
    out.push({ q, options: items.map((i) => i.t), correct: items.findIndex((i) => i.ok), explanation: str(x.explanation, 300).trim() });
    if (out.length >= count) break;
  }
  return out;
}

/* ---------- Gemini: ekta jaygay (quiz ar game duto-i eta use kore) ---------- */
function geminiErrInfo(body) {
  let msg = "", status = "", reason = "";
  try { const e = (JSON.parse(body) || {}).error || {}; msg = str(e.message, 300); status = str(e.status, 40); reason = str(arr(e.details).map((d) => d && d.reason).find(Boolean), 60); } catch { msg = str(body, 200); }
  return { msg, status, reason };
}
async function geminiGenerate({ yt, media, prompt }) {
  let withVideo = !!yt;
  const fails = [];                       // protita model-er byartha: { model, code, msg, status, reason }
  const build = (v) => [...(v && yt ? [{ file_data: { file_uri: yt } }] : []), ...media, { text: prompt }];
  const queue = GEMINI_MODELS.map((model) => ({ model, round: 1 }));
  for (const { model, round } of queue) {      // 503 (beshi chap) hole sheshe ar ekbar try hobe
    if (round === 2) await new Promise((ok) => setTimeout(ok, 3000));
    for (let attempt = 0; attempt < 2; attempt++) {
      let r;
      try {
        r = await postJson("https://generativelanguage.googleapis.com/v1beta/models/" + encodeURIComponent(model) + ":generateContent", { "x-goog-api-key": GEMINI_KEY },
          { contents: [{ role: "user", parts: build(withVideo) }], generationConfig: { responseMimeType: "application/json", temperature: 0.5, maxOutputTokens: 24576 } }, 120000);
      } catch (e) { console.error("gemini request failed:", e.message); fails.push({ model, code: 0, msg: str(e.message, 120), status: "", reason: "" }); break; }
      if ((r.status === 400 || r.status === 403) && withVideo) { withVideo = false; continue; }      // video porte na parle video chhara abar try
      if (r.status >= 300) { const info = geminiErrInfo(r.body); fails.push({ model, code: r.status, ...info }); console.error("gemini", model, r.status, r.body.slice(0, 400)); if (r.status === 503 && round === 1) queue.push({ model, round: 2 }); break; }
      let j = null; try { j = JSON.parse(r.body); } catch {}
      if (j && j.promptFeedback && j.promptFeedback.blockReason) return { err: "ai_blocked" };
      const cand = j && j.candidates && j.candidates[0];
      const text = cand && cand.content ? arr(cand.content.parts).map((x) => (x && x.text) || "").join("") : "";
      if (text) return { text, model, withVideo };
      fails.push({ model, code: 200, msg: "খালি উত্তর", status: "", reason: "" }); break;
    }
  }
  const keyBad = (f) => f.code === 401 || f.code === 403 || /API_KEY_INVALID|API key not valid/i.test(f.msg + f.reason);
  const regionBad = (f) => /location is not supported|not available in your country|not supported for the API use/i.test(f.msg);
  const pick = fails.find((f) => f.code !== 404) || fails[0];
  const detail = pick ? [pick.code || "", pick.status || pick.reason, pick.msg].filter(Boolean).join(" · ").slice(0, 300) : "";
  let err = "ai_failed";
  if (fails.some((f) => f.code === 429)) err = "ai_quota";
  else if (fails.length && fails.every(regionBad)) err = "ai_region";
  else if (fails.length && fails.every(keyBad)) err = "ai_key";
  else if (fails.length && fails.every((f) => f.code === 404)) err = "ai_model";
  return { err, detail };
}
const aiStatus = (err) => (err === "ai_quota" ? 429 : err === "ai_blocked" ? 422 : 502);
async function fetchPdfUrl(u, limit) {
  try {
    const g = /drive\.google\.com\/file\/d\/([\w-]+)/.exec(u) || /drive\.google\.com\/(?:open|uc)\?[^#]*id=([\w-]+)/.exec(u);
    if (g) u = "https://drive.google.com/uc?export=download&id=" + g[1];
    const host = new URL(u).hostname;
    if (/^(localhost|127\.|10\.|192\.168\.|169\.254\.|0\.)/.test(host)) return null;
    const ctl = new AbortController(), tm = setTimeout(() => ctl.abort(), 20000);
    const res = await fetch(u, { signal: ctl.signal, redirect: "follow" }); clearTimeout(tm);
    if (!res.ok) return null;
    const buf = Buffer.from(await res.arrayBuffer());
    if (buf.length > limit || buf.slice(0, 5).toString() !== "%PDF-") return null;
    return buf;
  } catch (e) { console.error("pdf fetch", e.message); return null; }
}
async function pdfPartsFrom(urls, maxFiles, budget) {
  const parts = []; let total = 0;
  for (const u of urls) {
    if (parts.length >= maxFiles) break;
    let buf = null;
    const m = /^\/media\/([a-f0-9]{32}\.pdf)$/i.exec(String(u));
    if (m) buf = await readMediaBuffer(m[1].toLowerCase(), budget - total);
    else if (/^https?:\/\//i.test(String(u))) buf = await fetchPdfUrl(String(u), budget - total);   // বাইরের লিংক (Google Drive সহ)
    if (!buf) continue;
    total += buf.length; parts.push({ inline_data: { mime_type: "application/pdf", data: buf.toString("base64") } });
  }
  return parts;
}
function aiJson(text) {
  const t = String(text || "").trim().replace(/^```(?:json)?\s*/i, "").replace(/```\s*$/, "").trim();
  try { return JSON.parse(t); } catch { const m = /\{[\s\S]*\}|\[[\s\S]*\]/.exec(t); if (!m) return null; try { return JSON.parse(m[0]); } catch { return null; } }
}
const AI_GAME_RANGE = { match: [4, 12, 8], speed: [5, 20, 10], hangman: [3, 10, 6], scramble: [4, 10, 6], tf: [6, 20, 12], fill: [5, 15, 8], order: [2, 6, 4], sort: [6, 20, 12], flash: [4, 16, 8], ladder: [8, 15, 10], wsearch: [4, 8, 6], typing: [5, 15, 8] };
function parseAiGameItems(type, text, count) {
  const data = aiJson(text); if (!data) return [];
  const list = Array.isArray(data) ? data : arr(data.items || data.pairs || data.words || data.questions);
  const out = [], seen = new Set();
  for (const x of list) {
    const r = gameItem(type, x, true);
    if (!r || seen.has(r.key)) continue;
    seen.add(r.key); out.push(r.item);
    if (out.length >= count) break;
  }
  return finalizeGameItems(type, out).map((i) => { if (i.explanation !== undefined) delete i.explanation; return i; });
}


/* ---------- Web Push (নোটিফিকেশন) ---------- */
let vapidReady = null, vapidPub = "";
async function pushInit() {
  if (!webpush || !dbh) return false;
  if (vapidReady !== null) return vapidReady;
  try {
    let v = await dbh.collection("settings").findOne({ _id: "vapid" });
    if (!v) { const k = webpush.generateVAPIDKeys(); v = { _id: "vapid", pub: k.publicKey, priv: k.privateKey }; await dbh.collection("settings").insertOne(v); }
    webpush.setVapidDetails(process.env.VAPID_SUBJECT || "mailto:admin@hscprephub.app", v.pub, v.priv); vapidPub = v.pub; vapidReady = true;
  } catch (e) { console.error("push init failed:", e.message); vapidReady = false; }
  return vapidReady;
}
async function pushSend(filter, payload) {
  try {
    if (!(await pushInit())) return;
    const subs = await dbh.collection("pushSubs").find(filter).toArray(), body = JSON.stringify(payload);
    await Promise.all(subs.map(async (s) => { try { await webpush.sendNotification(s.sub, body); } catch (e) { if (e.statusCode === 404 || e.statusCode === 410) await dbh.collection("pushSubs").deleteOne({ _id: s._id }); } }));
  } catch (e) { console.error("push failed:", e.message); }
}

const TTS_VOICES = ["Kore", "Puck", "Leda", "Zephyr", "Charon", "Fenrir", "Aoede", "Achird", "Sulafat", "Orus"];
const ttsCache = new Map();
async function geminiTts(text, voice) {
  try {
    const r = await postJson("https://generativelanguage.googleapis.com/v1beta/models/gemini-2.5-flash-preview-tts:generateContent", { "x-goog-api-key": GEMINI_KEY },
      { contents: [{ parts: [{ text: "Say in clear, warm, cheerful Bengali, like a friendly little robot helper: " + text }] }],
        generationConfig: { responseModalities: ["AUDIO"], speechConfig: { voiceConfig: { prebuiltVoiceConfig: { voiceName: voice } } } } }, 30000);
    if (r.status >= 300) { console.error("tts", r.status, String(r.body).slice(0, 200)); return null; }
    const part = arr(JSON.parse(r.body)?.candidates?.[0]?.content?.parts).find((x) => x?.inlineData?.data);
    return part ? Buffer.from(part.inlineData.data, "base64") : null;
  } catch (e) { console.error("tts failed:", e.message); return null; }
}
let lastDbError = "";
const STARTING_PAGE = "<!doctype html><html lang=bn><meta charset=utf-8><meta name=viewport content='width=device-width,initial-scale=1'><meta http-equiv=refresh content=6><title>HSC PrepHub</title><body style='font-family:system-ui,sans-serif;background:#0f172a;color:#e2e8f0;display:grid;place-items:center;min-height:100vh;margin:0;text-align:center;padding:24px'><div><div style='font-size:3rem'>🚀</div><h2>সাইট চালু হচ্ছে…</h2><p>সার্ভার ডেটাবেসের সাথে সংযুক্ত হচ্ছে। কয়েক সেকেন্ড পরে নিজে নিজেই রিফ্রেশ হবে।</p><p style='opacity:.6;font-size:.85rem'>বেশি সময় লাগলে অ্যাডমিন Render-এর Logs দেখুন।</p></div></body></html><!-- " + " ".repeat(300) + " -->";
async function route(req, res) {
  const url = new URL(req.url, "http://localhost");
  const p = url.pathname, M = req.method;

  if ((M === "GET" || M === "HEAD") && (p === "/" || p === "/index.html")) return serveIndex(req, res);
  if ((M === "GET" || M === "HEAD") && p.startsWith("/media/")) return serveMedia(req, res, p);
  if (M === "GET" && p === "/favicon.ico") { res.writeHead(204); return res.end(); }
  if (M === "GET" && p === "/api/push/key") { await pushInit(); return json(res, 200, { key: vapidPub }); }
  if (M === "POST" && p === "/api/push/subscribe") {
    const sess = getSession(req); if (!sess || sess.role !== "student") return json(res, 401, { error: "session" });
    const b = await readJson(req), s = b && b.sub;
    if (!s || !/^https:\/\//.test(String(s.endpoint || "")) || !isObj(s.keys) || !(await pushInit())) return json(res, 400, { error: "bad_request" });
    const id = sha256(s.endpoint);
    await dbh.collection("pushSubs").replaceOne({ _id: id }, { _id: id, studentId: sess.studentId, sub: { endpoint: s.endpoint, keys: { p256dh: str(s.keys.p256dh, 200), auth: str(s.keys.auth, 100) } }, at: new Date() }, { upsert: true });
    return json(res, 200, { ok: true });
  }
  const STATIC = { "/manifest.webmanifest": ["application/manifest+json", "manifest.webmanifest"], "/sw.js": ["application/javascript; charset=utf-8", "sw.js"], "/icon-192.png": ["image/png", "icon-192.png"], "/icon-512.png": ["image/png", "icon-512.png"] };
  if ((M === "GET" || M === "HEAD") && STATIC[p]) return fs.readFile(path.join(__dirname, "public", STATIC[p][1]), (e, b) => { if (e) return json(res, 404, { error: "not_found" }); res.writeHead(200, { "Content-Type": STATIC[p][0], "Cache-Control": p === "/sw.js" ? "no-cache" : "public, max-age=86400", "Service-Worker-Allowed": "/", "X-Content-Type-Options": "nosniff" }); res.end(M === "HEAD" ? undefined : b); });
  if (M === "GET" && p === "/api/health") return json(res, 200, { ok: true });

  if (M === "GET" && p === "/api/state") {
    const sess = getSession(req);
    if (req.headers.authorization && !sess) return json(res, 401, sessionBody(req));
    let role = "public", me = null;
    if (sess) {
      if (sess.role === "admin") { role = "admin"; me = currentAdmin(sess); }
      else { me = state.students.find((s) => s.id === sess.studentId); role = "student"; }
    }
    const since = url.searchParams.get("since");
    if (since !== null && Number(since) === state.rev) return json(res, 200, { unchanged: true, rev: state.rev, role });
    return json(res, 200, { role, rev: state.rev, me: me ? (role === "admin" ? pubAdmin(me) : pubStudent(me)) : null, db: viewFor(role, me) });
  }

  if (M === "POST" && p === "/api/admin/login") {
    const key = "admin|" + clientIp(req);
    if (limited(key)) return json(res, 429, { error: "rate_limited" });
    const b = await readJson(req);
    const admin = findAdmin(str(b.username, 100));
    const cand = admin ? verifyPass(admin.passHash, str(b.password, 300)) : null;
    if (!admin || cand === null) { addFail(key); return json(res, 401, { error: "invalid" }); }
    fails.delete(key);
    if (String(admin.passHash).startsWith("fb_")) { admin.passHash = sha256(cand); state.rev += 1; await saveState(); }
    return json(res, 200, { token: await newSession("admin", null, admin.id), role: "admin", rev: state.rev, me: pubAdmin(admin), db: viewFor("admin") });
  }

  if (M === "GET" && p === "/api/admin/admins") {
    const sess = getSession(req);
    if (!sess || sess.role !== "admin") return json(res, 401, sessionBody(req));
    return json(res, 200, { admins: state.admins.map(pubAdmin) });
  }

  if (M === "POST" && p === "/api/admin/admins") {
    const sess = getSession(req);
    if (!sess || sess.role !== "admin") return json(res, 401, sessionBody(req));
    const me = currentAdmin(sess);
    if (!me?.owner) return json(res, 403, { error: "owner_only" });
    const key = "newadmin|" + clientIp(req);
    if (limited(key, 10)) return json(res, 429, { error: "rate_limited" });
    const b = await readJson(req);
    const username = str(b.username, 100).trim();
    const name = str(b.name, 100).trim() || username;
    const pass = str(b.password, 300);
    if (!/^[a-zA-Z0-9_.-]{3,40}$/.test(username)) return json(res, 400, { error: "bad_username" });
    if (pass.length < 6) return json(res, 400, { error: "too_short" });
    if (findAdmin(username)) { addFail(key); return json(res, 409, { error: "exists" }); }
    const admin = { id: uid(), username, passHash: sha256(pass), name, owner: false, permissions: cleanPerms(b.permissions), created: new Date().toISOString() };
    state.admins.push(admin);
    state.rev += 1;
    await saveState();
    return json(res, 200, { ok: true, admin: pubAdmin(admin) });
  }

  if (M === "POST" && p.startsWith("/api/admin/admins/") && p.endsWith("/permissions")) {
    const sess = getSession(req);
    if (!sess || sess.role !== "admin") return json(res, 401, sessionBody(req));
    const me = currentAdmin(sess);
    if (!me?.owner) return json(res, 403, { error: "owner_only" });
    const id = p.slice("/api/admin/admins/".length, -"/permissions".length);
    const target = state.admins.find((a) => a.id === id);
    if (!target) return json(res, 404, { error: "not_found" });
    if (target.owner) return json(res, 400, { error: "owner_has_full_access" });
    const b = await readJson(req);
    target.permissions = cleanPerms(b.permissions);
    state.rev += 1;
    await saveState();
    return json(res, 200, { ok: true, admin: pubAdmin(target) });
  }

  if (M === "DELETE" && p.startsWith("/api/admin/admins/")) {
    const sess = getSession(req);
    if (!sess || sess.role !== "admin") return json(res, 401, sessionBody(req));
    const me = currentAdmin(sess);
    if (!me?.owner) return json(res, 403, { error: "owner_only" });
    const id = p.slice("/api/admin/admins/".length);
    const target = state.admins.find((a) => a.id === id);
    if (!target) return json(res, 404, { error: "not_found" });
    if (target.owner) return json(res, 400, { error: "cannot_remove_owner" });
    state.admins = state.admins.filter((a) => a.id !== id);
    state.rev += 1;
    revokeWhere((s) => s.role === "admin" && s.adminId === id);     // oi admin-ke ekhoni logout kore dao
    await saveState();
    return json(res, 200, { ok: true });
  }

  if (M === "POST" && p === "/api/admin/password") {
    const sess = getSession(req);
    if (!sess || sess.role !== "admin") return json(res, 401, sessionBody(req));
    const me = currentAdmin(sess);
    if (!me) return json(res, 401, { error: "session" });
    const key = "apw|" + clientIp(req);
    if (limited(key, 5)) return json(res, 429, { error: "rate_limited" });
    const b = await readJson(req);
    const next = str(b.next, 300);
    if (verifyPass(me.passHash, str(b.current, 300)) === null) { addFail(key); return json(res, 401, { error: "bad_current" }); }
    if (next.length < 6) return json(res, 400, { error: "too_short" });
    me.passHash = sha256(next);
    revokeWhere((s, k) => s.role === "admin" && s.adminId === me.id && k !== sess.key);   // amar onno device-er session bondho
    state.rev += 1;
    await saveState();
    return json(res, 200, { ok: true });
  }

  if (M === "POST" && p === "/api/admin/student-pin") {
    const sess = getSession(req);
    if (!sess || sess.role !== "admin") return json(res, 401, sessionBody(req));
    if (adminPerms(sess) && !adminPerms(sess).students) return json(res, 403, { error: "no_permission" });
    const b = await readJson(req);
    const pin = str(b.pin, 200);
    if (pin.length < 4) return json(res, 400, { error: "too_short" });
    if (!state.students.some((x) => x.id === b.studentId)) return json(res, 404, { error: "no_student" });
    const hash = await hashPin(pin);
    const st = state.students.find((x) => x.id === b.studentId);
    if (!st) return json(res, 404, { error: "no_student" });
    st.pinHash = hash;
    state.rev += 1; st._rev = state.rev;
    revokeStudent(st.id, "pin_reset");
    await saveState();
    return json(res, 200, { ok: true, rev: state.rev });
  }

  if (M === "PUT" && p === "/api/admin/state") {
    const sess = getSession(req);
    if (!sess || sess.role !== "admin") return json(res, 401, { error: "session" });
    const b = await readJson(req);
    if (!isObj(b.db)) return json(res, 400, { error: "bad_request" });
    const baseRev = Number.isFinite(Number(b.baseRev)) ? Number(b.baseRev) : 0;
    await applyAdminState(b.db, baseRev, b.replace === true, sess);
    return json(res, 200, { role: "admin", rev: state.rev, db: viewFor("admin") });
  }

  if (M === "POST" && (p === "/api/admin/logout" || p === "/api/student/logout")) {
    const sess = getSession(req);
    if (sess) { delete sessions[sess.key]; saveSessions(); }
    return json(res, 200, { ok: true });
  }

  /* ---------- notun: alada "account toiri" ar "login" ---------- */
  if (M === "POST" && p === "/api/student/register") {
    const ip = clientIp(req);
    const b = await readJson(req);
    const name = str(b.name, 100).trim();
    const email = str(b.email, 200).trim().toLowerCase();
    const pass = str(b.password, 200);
    if (mailReady()) return json(res, 403, { error: "verify_required" });   // ইমেইল কোড ছাড়া অ্যাকাউন্ট নয়
    if (!name || !/^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(email) || pass.length < 6) return json(res, 400, { error: "invalid_input" });
    if (limited("new|" + ip, 20)) return json(res, 429, { error: "rate_limited" });
    if (state.students.some((x) => x.email === email)) { addFail("new|" + ip); return json(res, 409, { error: "email_exists" }); }
    const pinHash = await hashPin(pass);
    if (state.students.some((x) => x.email === email)) return json(res, 409, { error: "email_exists" });   // hash korar somoy onno keu khule thakle
    addFail("new|" + ip);
    const student = { id: uid(), name, email, pinHash, joined: new Date().toISOString(), _rev: state.rev + 1 };
    state.students.push(student);
    state.rev += 1;
    await saveState();
    const meta = reqMeta(req); recordLogin(student, meta, "register");
    return json(res, 200, { token: await newSession("student", student.id, null, meta), role: "student", rev: state.rev, me: pubStudent(student), db: viewFor("student", student) });
  }

  /* ---------- নতুন: অ্যাকাউন্ট খুলতে ইমেইলে ৬ digit কোড → কোড দিন → পাসওয়ার্ড বানান ---------- */
  if (M === "POST" && p === "/api/student/signup-code") {
    const ip = clientIp(req);
    const b = await readJson(req);
    const name = str(b.name, 100).trim();
    const email = str(b.email, 200).trim().toLowerCase();
    if (!name || !/^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(email)) return json(res, 400, { error: "invalid_input" });
    if (!mailReady()) return json(res, 503, { error: "mail_off" });
    const key = "sgi|" + ip;
    if (limited(key, 8)) return json(res, 429, { error: "rate_limited" });
    if (state.students.some((x) => x.email === email)) return json(res, 409, { error: "email_exists" });
    const old = signups.get(email);
    if (old && Date.now() - old.sent < 60 * 1000) return json(res, 200, { ok: true, wait: true });
    addFail(key);
    const code = String(crypto.randomInt(0, 1000000)).padStart(6, "0");
    signups.set(email, { hash: sha256("su:" + code + ":" + email), name, exp: Date.now() + RESET_TTL, tries: 0, sent: Date.now() });
    try { await sendMail(email, "অ্যাকাউন্ট ভেরিফিকেশন কোড", signupMailHtml(name, code)); }
    catch (e) { console.error("signup mail failed:", e.message); signups.delete(email); return json(res, 502, { error: "mail_failed" }); }
    return json(res, 200, { ok: true });
  }
  if (M === "POST" && p === "/api/student/signup-verify") {
    const ip = clientIp(req);
    const b = await readJson(req);
    const email = str(b.email, 200).trim().toLowerCase();
    const code = str(b.code, 10).trim();
    const pass = str(b.password, 200);
    if (!/^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(email) || !/^\d{6}$/.test(code) || pass.length < 6) return json(res, 400, { error: "invalid_input" });
    const key = "sgv|" + ip;
    if (limited(key, 12)) return json(res, 429, { error: "rate_limited" });
    const r = signups.get(email);
    if (!r || r.exp < Date.now()) { addFail(key); return json(res, 400, { error: "bad_code" }); }
    r.tries += 1;
    if (r.tries > 5) { signups.delete(email); addFail(key); return json(res, 400, { error: "bad_code" }); }
    if (!safeEq(r.hash, sha256("su:" + code + ":" + email))) { addFail(key); return json(res, 400, { error: "bad_code" }); }
    if (state.students.some((x) => x.email === email)) { signups.delete(email); return json(res, 409, { error: "email_exists" }); }
    signups.delete(email);
    const pinHash = await hashPin(pass);
    if (state.students.some((x) => x.email === email)) return json(res, 409, { error: "email_exists" });
    const student = { id: uid(), name: r.name, email, pinHash, emailVerified: true, joined: new Date().toISOString(), _rev: state.rev + 1 };
    state.students.push(student);
    state.rev += 1;
    await saveState();
    const meta = reqMeta(req); recordLogin(student, meta, "register");
    return json(res, 200, { token: await newSession("student", student.id, null, meta), role: "student", rev: state.rev, me: pubStudent(student), db: viewFor("student", student) });
  }

  if (M === "POST" && p === "/api/student/login") {
    const ip = clientIp(req);
    const b = await readJson(req);
    const email = str(b.email, 200).trim().toLowerCase();
    const pass = str(b.password, 200);
    if (!/^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(email) || !pass) return json(res, 400, { error: "invalid_input" });
    const key = "stu|" + ip + "|" + email;
    if (limited(key)) return json(res, 429, { error: "rate_limited" });
    const s0 = state.students.find((x) => x.email === email);
    if (!s0 || !s0.pinHash) { await hashPin(pass); addFail(key); return json(res, 401, { error: "bad_credentials" }); }   // email ache kina bujhte dei na
    if (!(await verifyPin(email, s0.pinHash, pass))) { addFail(key); return json(res, 401, { error: "bad_credentials" }); }
    const student = state.students.find((x) => x.id === s0.id);
    if (!student) return json(res, 401, { error: "bad_credentials" });
    if (!student.pinHash.startsWith("pbkdf2$")) { student.pinHash = await hashPin(pass); await saveState(); }   // purono hash upgrade
    fails.delete(key);
    const meta = reqMeta(req); recordLogin(student, meta, "login");
    revokeStudent(student.id, "other_device");          // ek account = ek device
    return json(res, 200, { token: await newSession("student", student.id, null, meta), role: "student", rev: state.rev, me: pubStudent(student), db: viewFor("student", student) });
  }

  /* ---------- purono Service Worker ke nijei bondho kore deya ---------- */
  if ((M === "GET" || M === "HEAD") && p === "/sw.js") {
    res.writeHead(200, { "Content-Type": "application/javascript; charset=utf-8", "Cache-Control": "no-cache", "X-Content-Type-Options": "nosniff" });
    return res.end(M === "HEAD" ? undefined : 'self.addEventListener("install",()=>self.skipWaiting());self.addEventListener("activate",e=>e.waitUntil((async()=>{for(const k of await caches.keys())await caches.delete(k);await self.registration.unregister();})()));');
  }

  /* ---------- admin: kon student kothay login (device, IP, jaygar naam) ---------- */
  if (M === "GET" && p === "/api/admin/login-summary") {
    const sess = getSession(req);
    if (!sess || sess.role !== "admin") return json(res, 401, sessionBody(req));
    if (adminPerms(sess) && !adminPerms(sess).students) return json(res, 403, { error: "no_permission" });
    const out = {}, dayAgo = Date.now() - 864e5;
    for (const s of state.students) {
      const act = activeSessions(s.id).sort((a, b) => (b.last || b.at || 0) - (a.last || a.at || 0))[0];
      const mine = loginLog.filter((e) => e.sid === s.id);
      const lastLog = mine[mine.length - 1];
      const geo = act ? ((mine.slice().reverse().find((e) => e.ip === act.ip) || {}).geo || null) : null;
      out[s.id] = {
        online: !!act && Date.now() - (act.last || act.at || 0) < 3 * 60 * 1000,
        active: act ? { ip: act.ip || "", dev: devName(act.ua), at: act.at || 0, last: act.last || act.at || 0, geo } : null,
        lastLogin: lastLog ? lastLog.at : 0,
        switches24h: mine.filter((e) => e.at > dayAgo && e.kicked).length,
        logins24h: mine.filter((e) => e.at > dayAgo).length,
        spots7d: (() => { const m = new Map(), wk = Date.now() - 7 * 864e5;   // গত ৭ দিনে কোন কোন ডিভাইস + জায়গা থেকে লগইন
          for (const e of mine) { if (e.at < wk) continue; const k = (e.dev || "") + "|" + (e.ip || ""); const o = m.get(k) || { dev: e.dev || "", ip: e.ip || "", place: (e.geo && e.geo.place) || "", n: 0, last: 0 }; o.n++; o.last = Math.max(o.last, e.at); m.set(k, o); }
          return [...m.values()].sort((x, y) => y.last - x.last).slice(0, 6); })(),
        emailVerified: s.emailVerified === true
      };
    }
    return json(res, 200, { ok: true, summary: out });
  }
  if (M === "GET" && p === "/api/admin/student-logins") {
    const sess = getSession(req);
    if (!sess || sess.role !== "admin") return json(res, 401, sessionBody(req));
    if (adminPerms(sess) && !adminPerms(sess).students) return json(res, 403, { error: "no_permission" });
    const sid = str(url.searchParams.get("studentId"), 64);
    if (!state.students.some((s) => s.id === sid)) return json(res, 404, { error: "no_student" });
    const log = loginLog.filter((e) => e.sid === sid).slice(-40).reverse();
    const active = activeSessions(sid).map((x) => ({ ip: x.ip || "", dev: devName(x.ua), at: x.at || 0, last: x.last || x.at || 0 }));
    return json(res, 200, { ok: true, active, log });
  }
  if (M === "POST" && p === "/api/admin/force-logout") {
    const sess = getSession(req);
    if (!sess || sess.role !== "admin") return json(res, 401, sessionBody(req));
    if (adminPerms(sess) && !adminPerms(sess).students) return json(res, 403, { error: "no_permission" });
    const b = await readJson(req);
    const sid = str(b.studentId, 64);
    if (!state.students.some((s) => s.id === sid)) return json(res, 404, { error: "no_student" });
    revokeStudent(sid, "admin_logout");
    return json(res, 200, { ok: true });
  }

  /* ---------- notun: thumbnail / chhobi upload (admin) ---------- */
  if (M === "POST" && p === "/api/admin/upload-image") {
    const sess = getSession(req);
    if (!sess || sess.role !== "admin") return json(res, 401, sessionBody(req));
    if (adminPerms(sess) && !adminPerms(sess).courses) return json(res, 403, { error: "no_permission" });
    const b = await readJson(req);
    const data = typeof b.data === "string" ? b.data : "";
    if (data.length > MAX_IMG_B64) return json(res, 413, { error: "too_large" });
    if (!IMG_DATA.test(data)) return json(res, 400, { error: "bad_image" });
    const url = await externalize(data);
    if (typeof url !== "string" || !url.startsWith("/media/")) return json(res, 400, { error: "bad_image" });
    return json(res, 200, { ok: true, url });
  }

  /* ---------- notun: AI connection test (kon model/key-e ki problem) ---------- */
  if (M === "GET" && p === "/api/admin/ai-test") {
    const sess = getSession(req);
    if (!sess || sess.role !== "admin") return json(res, 401, sessionBody(req));
    if (adminPerms(sess) && !adminPerms(sess).quizzes) return json(res, 403, { error: "no_permission" });
    if (!GEMINI_KEY) return json(res, 200, { ok: true, configured: false, results: [] });
    const a = currentAdmin(sess);
    if (aiLimited("aitest|" + (a ? a.id : "owner"), 8)) return json(res, 429, { error: "rate_limited" });
    const raw = String(process.env.GEMINI_API_KEY || "");
    const out = { ok: true, configured: true, keyLen: GEMINI_KEY.length, keyPrefixOk: /^(AIza|AQ\.)/.test(GEMINI_KEY), hadSpacesOrQuotes: raw !== GEMINI_KEY, results: [] };
    for (const model of GEMINI_MODELS) {
      try {
        const r = await postJson("https://generativelanguage.googleapis.com/v1beta/models/" + encodeURIComponent(model) + ":generateContent", { "x-goog-api-key": GEMINI_KEY },
          { contents: [{ role: "user", parts: [{ text: "Reply with the single word OK" }] }], generationConfig: { maxOutputTokens: 32 } }, 30000);
        out.results.push({ model, code: r.status, ok: r.status < 300, ...(r.status >= 300 ? geminiErrInfo(r.body) : {}) });
      } catch (e) { out.results.push({ model, code: 0, ok: false, msg: str(e.message, 120) }); }
    }
    return json(res, 200, out);
  }

  /* ---------- notun: AI diye course / class / material theke GAME toiri (admin) ---------- */
  if (M === "POST" && p === "/api/admin/ai-game") {
    const sess = getSession(req);
    if (!sess || sess.role !== "admin") return json(res, 401, sessionBody(req));
    if (adminPerms(sess) && !adminPerms(sess).quizzes) return json(res, 403, { error: "no_permission" });
    if (!GEMINI_KEY) return json(res, 503, { error: "ai_not_configured" });
    const a = currentAdmin(sess);
    if (aiLimited("ai|" + (a ? a.id : "owner"), 12)) return json(res, 429, { error: "rate_limited" });
    const b = await readJson(req);
    const type = AI_GAME_RANGE[b.type] ? b.type : null;
    if (!type) return json(res, 400, { error: "bad_type" });
    const course = state.courses.find((c) => c.id === b.courseId);
    if (!course) return json(res, 404, { error: "no_class" });
    const [lo, hi, def] = AI_GAME_RANGE[type];
    const count = Math.min(hi, Math.max(lo, parseInt(b.count, 10) || def));
    const notes = str(b.notes, 20000).trim();
    let yt = null, pdfUrls = [], label = "", ctxText = "";
    if (b.scope === "material") {
      const mat = arr(course.materials).find((m) => m.id === b.materialId);
      if (!mat) return json(res, 404, { error: "no_material" });
      label = "ম্যাটেরিয়াল: " + str(mat.title, 150); ctxText = str(mat.desc, 1000);
      if (b.usePdf !== false) pdfUrls = [mat.url];
    } else if (b.scope === "class") {
      const chapter = arr(course.chapters).find((x) => x.id === b.chapterId);
      const cls = chapter && arr(chapter.classes).find((x) => x.id === b.classId);
      if (!cls) return json(res, 404, { error: "no_class" });
      label = "ক্লাস: " + str(cls.title, 200) + " (অধ্যায়: " + str(chapter.title, 200) + ")";
      if (b.useVideo !== false && cls.videoType !== "local" && cls.videoType !== "embed") yt = ytNormalize(cls.videoSource);
      if (b.usePdf !== false) pdfUrls = arr(cls.pdfs);
    } else if (b.scope === "chapter") {
      const chapter = arr(course.chapters).find((x) => x.id === b.chapterId);
      if (!chapter) return json(res, 404, { error: "no_class" });
      label = "অধ্যায়: " + str(chapter.title, 200);
      ctxText = arr(chapter.classes).map((c) => "- " + str(c.title, 150)).join("\n").slice(0, 4000);
      if (b.usePdf !== false) pdfUrls = arr(chapter.classes).flatMap((c) => arr(c.pdfs));
    } else {
      label = "পুরো কোর্স";
      ctxText = arr(course.chapters).map((ch) => "- " + str(ch.title, 150) + ": " + arr(ch.classes).map((c) => str(c.title, 120)).join(", ")).join("\n").slice(0, 4000);
      if (b.usePdf !== false) pdfUrls = [...arr(course.materials).filter((m) => m.type === "pdf" || m.type === "book").map((m) => m.url), ...arr(course.chapters).flatMap((ch) => arr(ch.classes).flatMap((c) => arr(c.pdfs)))];
    }
    const media = await pdfPartsFrom(pdfUrls, b.scope === "course" ? 3 : 3, 12 * 1024 * 1024);
    const MCQ = `প্রতিটিতে ঠিক ৪টি অপশন, ঠিক একটি সঠিক, বাকি তিনটি বিশ্বাসযোগ্য ভুল।`;
    const spec = {
      match: `ঠিক ${count}টি জোড়া বানাও: "a" = গুরুত্বপূর্ণ শব্দ/ধারণা/সূত্রের নাম (সর্বোচ্চ ৪ শব্দ), "b" = তার সংক্ষিপ্ত অর্থ বা সূত্র/বৈশিষ্ট্য (এক লাইনে, ১০০ অক্ষরের মধ্যে)। প্রতিটি "a" আলাদা হবে।\nফরম্যাট: {"items":[{"a":"...","b":"..."}]}`,
      flash: `ঠিক ${count}টি ফ্ল্যাশকার্ড বানাও: "a" = সামনের পাশ (শব্দ/ধারণা/প্রশ্ন, ছোট), "b" = পেছনের পাশ (সংক্ষিপ্ত উত্তর বা ব্যাখ্যা, ১২০ অক্ষরের মধ্যে)। প্রতিটি "a" আলাদা হবে।\nফরম্যাট: {"items":[{"a":"...","b":"..."}]}`,
      speed: `ঠিক ${count}টি MCQ প্রশ্ন বানাও। ${MCQ} প্রশ্ন ছোট ও পরিষ্কার হবে, যেন দ্রুত উত্তর দেওয়া যায়।\nফরম্যাট: {"items":[{"q":"...","options":["...","...","...","..."],"correct":0}]} ("correct" হলো সঠিক অপশনের ইনডেক্স, ০ থেকে ৩)`,
      ladder: `ঠিক ${count}টি MCQ প্রশ্ন বানাও, সহজ থেকে ক্রমে কঠিন (প্রথমটি সবচেয়ে সহজ, শেষটি সবচেয়ে কঠিন)। ${MCQ}\nফরম্যাট: {"items":[{"q":"...","options":["...","...","...","..."],"correct":0}]} ("correct" হলো সঠিক অপশনের ইনডেক্স, ০ থেকে ৩)`,
      fill: `ঠিক ${count}টি শূন্যস্থান পূরণের প্রশ্ন বানাও। "q" বাক্যের মধ্যে ঠিক একটি জায়গায় চারটি আন্ডারস্কোর "____" রাখো (সেখানে সঠিক শব্দ বসবে)। ${MCQ}\nফরম্যাট: {"items":[{"q":"কম্পিউটারের মস্তিষ্ক হলো ____","options":["...","...","...","..."],"correct":0}]}`,
      hangman: `ঠিক ${count}টি গুরুত্বপূর্ণ ইংরেজি পরিভাষা/শব্দ বেছে নাও (শুধু A-Z অক্ষর, ৩ থেকে ১৫ অক্ষর, ফাঁকা বা চিহ্ন ছাড়া একটিমাত্র শব্দ) এবং প্রতিটির জন্য বাংলায় ছোট হিন্ট দাও (হিন্টে শব্দটি নিজে লিখবে না)।\nফরম্যাট: {"items":[{"word":"ALGORITHM","hint":"..."}]}`,
      scramble: `ঠিক ${count}টি গুরুত্বপূর্ণ ইংরেজি পরিভাষা/শব্দ বেছে নাও (শুধু A-Z অক্ষর, ৪ থেকে ১০ অক্ষর, একটিমাত্র শব্দ) এবং প্রতিটির জন্য বাংলায় ছোট হিন্ট দাও (হিন্টে শব্দটি নিজে লিখবে না)। শব্দের অক্ষর এলোমেলো করে শিক্ষার্থী সাজাবে।\nফরম্যাট: {"items":[{"word":"ALGORITHM","hint":"..."}]}`,
      wsearch: `ঠিক ${count}টি গুরুত্বপূর্ণ ইংরেজি পরিভাষা/শব্দ বেছে নাও (শুধু A-Z অক্ষর, ৪ থেকে ১০ অক্ষর, একটিমাত্র শব্দ) এবং প্রতিটির জন্য বাংলায় ছোট হিন্ট দাও (হিন্টে শব্দটি নিজে লিখবে না)। শব্দগুলো গ্রিডে লুকানো থাকবে।\nফরম্যাট: {"items":[{"word":"ALGORITHM","hint":"..."}]}`,
      tf: `ঠিক ${count}টি বাক্য বানাও যেগুলো ঠিক অথবা ভুল। প্রায় অর্ধেক ঠিক, অর্ধেক ভুল হবে। ভুল বাক্যগুলো বিশ্বাসযোগ্য কিন্তু সুনির্দিষ্টভাবে ভুল হবে। "ok" = বাক্যটি ঠিক হলে true, ভুল হলে false। "why" = এক লাইনের ব্যাখ্যা।\nফরম্যাট: {"items":[{"s":"...","ok":true,"why":"..."}]}`,
      order: `ঠিক ${count}টি ক্রম সাজানোর প্রশ্ন বানাও। প্রতিটিতে "q" = কোন প্রক্রিয়া/ঘটনার ধাপ (শিরোনাম), "steps" = সঠিক ক্রমে ৩ থেকে ৬টি ছোট ধাপ (প্রতিটি ১০০ অক্ষরের মধ্যে)।\nফরম্যাট: {"items":[{"q":"...","steps":["ধাপ ১","ধাপ ২","ধাপ ৩"]}]}`,
      sort: `ঠিক ${count}টি আইটেম বানাও যেগুলো ২ থেকে ৩টি বিভাগে ভাগ করা যায়। "t" = আইটেম (ছোট), "cat" = বিভাগের নাম (সংক্ষিপ্ত)। মোট ২–৩টি আলাদা বিভাগ থাকবে এবং প্রতিটি বিভাগে অন্তত ২টি আইটেম থাকবে।\nফরম্যাট: {"items":[{"t":"Keyboard","cat":"Input"}]}`,
      typing: `ঠিক ${count}টি প্রশ্ন বানাও যার উত্তর একটিমাত্র ছোট শব্দ/পরিভাষা/সংখ্যা। "answers" = গ্রহণযোগ্য উত্তরের তালিকা (বানান বা ভাষার বিকল্পসহ, সর্বোচ্চ ৩টি), "hint" = ছোট হিন্ট।\nফরম্যাট: {"items":[{"q":"...","answers":["..."],"hint":"..."}]}`
    }[type];
    const prompt = `তুমি বাংলাদেশের HSC স্তরের একজন অভিজ্ঞ শিক্ষক এবং শিক্ষামূলক গেম ডিজাইনার। নিচের উপকরণ (ভিডিও / পিডিএফ / নোট / কোর্সের রূপরেখা) থেকে শিক্ষার্থীদের জন্য একটি গেম সেট বানাও।
কোর্স: ${str(course.title, 200)}
উৎস: ${label}${ctxText ? "\nতথ্য:\n" + ctxText : ""}

${spec}

নিয়ম:
- বাংলায় লেখো; পারিভাষিক শব্দ ইংরেজিতে থাকতে পারে (hangman এ শব্দ অবশ্যই ইংরেজি)।
- শুধু দেওয়া উপকরণের ভিত্তিতে বানাও, নিজে থেকে তথ্য বানিয়ে বলবে না। উপকরণ না থাকলে কোর্স/ক্লাসের নাম ও HSC সিলেবাসের নির্ভরযোগ্য জ্ঞান থেকে করো।
- আইটেমগুলো আলাদা আলাদা বিষয়ের ওপর হবে, পুনরাবৃত্তি নয়।
শুধু JSON ফেরত দাও।${notes ? "\n\nশিক্ষকের নোট / ট্রান্সক্রিপ্ট:\n" + notes : ""}`;
    const g = await geminiGenerate({ yt, media, prompt });
    if (!g.text) return json(res, aiStatus(g.err), { error: g.err || "ai_failed", detail: g.detail || "" });
    const items = parseAiGameItems(type, g.text, count);
    if (items.length < lo) return json(res, 502, { error: "ai_bad_output" });
    return json(res, 200, { ok: true, type, items, used: { video: g.withVideo && !!yt, pdf: media.length > 0, notes: !!notes }, label, model: g.model });
  }

  /* ---------- student: class theke AI note ---------- */
  if (M === "POST" && p === "/api/student/ai-note") {
    const sess = getSession(req);
    if (!sess || sess.role !== "student") return json(res, 401, sessionBody(req));
    if (!GEMINI_KEY) return json(res, 503, { error: "ai_not_configured" });
    const b = await readJson(req);
    const course = state.courses.find((c) => c.id === b.courseId);
    const chapter = course && arr(course.chapters).find((x) => x.id === b.chapterId);
    const cls = chapter && arr(chapter.classes).find((x) => x.id === b.classId);
    if (!cls) return json(res, 404, { error: "no_class" });
    const paid = (id) => arr(state.payments).some((x) => x.studentId === sess.studentId && x.courseId === id && x.status === "Approved");
    if (!paid(course.id) && !state.courses.some((c) => c.isCombo && arr(c.comboIds).includes(course.id) && paid(c.id))) return json(res, 403, { error: "locked" });
    const key = course.id + "|" + cls.id + "|" + cls.videoSource;
    const cache = (global.aiNotes = global.aiNotes || new Map());
    if (cache.has(key)) return json(res, 200, { ok: true, ...cache.get(key) });
    if (aiLimited("note|" + sess.studentId, 6)) return json(res, 429, { error: "rate_limited" });
    const yt = cls.videoType !== "local" && cls.videoType !== "embed" ? ytNormalize(cls.videoSource) : null;
    const media = await pdfPartsFrom(arr(cls.pdfs), 2, 12 * 1024 * 1024);
    const prompt = `HSC শিক্ষার্থীর জন্য এই ক্লাসের (ভিডিও/PDF) সবচেয়ে গুরুত্বপূর্ণ কথাগুলো বাংলায় ছোট বুলেট নোট করো (সর্বোচ্চ ১৫টি, প্রতিটি "• " দিয়ে আলাদা লাইনে)। উপকরণে যা নেই তা বানিয়ে লিখবে না।\nকোর্স: ${str(course.title, 200)}\nঅধ্যায়: ${str(chapter.title, 200)}\nক্লাস: ${str(cls.title, 200)}\nফরম্যাট: {"note":"..."}`;
    const r = await geminiGenerate({ yt, media, prompt });
    let note = "";
    try { note = str(JSON.parse(r.text).note, 5000).trim(); } catch (e) {}
    if (!note) return json(res, 502, { error: r.err || "ai_failed" });
    const out = { note, fromSource: !!(r.withVideo || media.length) };
    cache.set(key, out);
    return json(res, 200, { ok: true, ...out });
  }

  /* ---------- notun: AI diye class theke quiz toiri (admin) ---------- */
  if (M === "POST" && p === "/api/admin/ai-quiz") {
    const sess = getSession(req);
    if (!sess || sess.role !== "admin") return json(res, 401, sessionBody(req));
    if (adminPerms(sess) && !adminPerms(sess).quizzes) return json(res, 403, { error: "no_permission" });
    if (!GEMINI_KEY) return json(res, 503, { error: "ai_not_configured" });
    const a = currentAdmin(sess);
    if (aiLimited("ai|" + (a ? a.id : "owner"), 12)) return json(res, 429, { error: "rate_limited" });
    const b = await readJson(req);
    const course = state.courses.find((c) => c.id === b.courseId);
    const chapter = course && arr(course.chapters).find((x) => x.id === b.chapterId);
    const cls = chapter && arr(chapter.classes).find((x) => x.id === b.classId);
    if (!cls) return json(res, 404, { error: "no_class" });
    const count = Math.min(50, Math.max(3, parseInt(b.count, 10) || 10));
    const diff = { easy: "সহজ", medium: "মাঝারি", hard: "কঠিন", mixed: "সহজ-মাঝারি-কঠিন মিশিয়ে" }[b.difficulty] || "সহজ-মাঝারি-কঠিন মিশিয়ে";
    const notes = str(b.notes, 20000).trim();
    const yt = b.useVideo !== false && cls.videoType !== "local" && cls.videoType !== "embed" ? ytNormalize(cls.videoSource) : null;
    const pdfParts = [];
    if (b.usePdf !== false) {
      let total = 0;
      for (const u of arr(cls.pdfs).slice(0, 3)) {
        const m = /^\/media\/([a-f0-9]{32}\.pdf)$/.exec(String(u)); if (!m) continue;
        const buf = await readMediaBuffer(m[1], 12 * 1024 * 1024 - total); if (!buf) continue;
        total += buf.length; pdfParts.push({ inline_data: { mime_type: "application/pdf", data: buf.toString("base64") } });
      }
    }
    const prompt = `তুমি বাংলাদেশের HSC স্তরের একজন অভিজ্ঞ শিক্ষক। নিচের ক্লাসের উপকরণ (ভিডিও / পিডিএফ / নোট) থেকে ঠিক ${count}টি MCQ প্রশ্ন বানাও।
কোর্স: ${str(course.title, 200)}
অধ্যায়: ${str(chapter.title, 200)}
ক্লাস: ${str(cls.title, 200)}
কঠিনতা: ${diff}

নিয়ম:
- প্রশ্ন ও অপশন বাংলায় লেখো; পারিভাষিক শব্দ ইংরেজিতে রাখা যাবে।
- প্রতিটি প্রশ্নে ঠিক ৪টি অপশন থাকবে, ঠিক একটি সঠিক, বাকি তিনটি বিশ্বাসযোগ্য কিন্তু ভুল।
- শুধু দেওয়া উপকরণে যা আছে তার ভিত্তিতে প্রশ্ন করো; উপকরণে নেই এমন তথ্য বানিয়ে বলবে না।
- কোনো উপকরণ না থাকলে ক্লাসের নাম ও HSC সিলেবাসের নির্ভরযোগ্য জ্ঞান থেকে প্রশ্ন করো।
- প্রশ্নগুলো আলাদা আলাদা বিষয়ের ওপর হবে, একই প্রশ্ন বারবার নয়।
- "correct" হলো সঠিক অপশনের ইনডেক্স (০ থেকে শুরু, ০-৩)।
- "explanation" এ এক লাইনে সংক্ষিপ্ত ব্যাখ্যা দাও।
শুধু JSON ফেরত দাও, এই ফরম্যাটে: {"questions":[{"q":"...","options":["...","...","...","..."],"correct":0,"explanation":"..."}]}${notes ? "\n\nশিক্ষকের নোট / ট্রান্সক্রিপ্ট:\n" + notes : ""}`;
    const g = await geminiGenerate({ yt, media: pdfParts, prompt });
    if (!g.text) return json(res, aiStatus(g.err), { error: g.err || "ai_failed", detail: g.detail || "" });
    const questions = parseAiQuestions(g.text, count);
    if (questions.length < 3) return json(res, 502, { error: "ai_bad_output" });
    return json(res, 200, { ok: true, questions, used: { video: g.withVideo && !!yt, pdf: pdfParts.length > 0, notes: !!notes }, model: g.model });
  }

  /* ---------- notun: password bhule gele (email-e 6 digit code) ---------- */
  if (M === "POST" && p === "/api/student/forgot") {
    const ip = clientIp(req);
    const b = await readJson(req);
    const email = str(b.email, 200).trim().toLowerCase();
    if (!/^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(email)) return json(res, 400, { error: "invalid_input" });
    if (!mailReady()) return json(res, 200, { ok: true, mail: false });
    const key = "fgi|" + ip;
    if (limited(key, 5)) return json(res, 429, { error: "rate_limited" });
    addFail(key);
    const st = state.students.find((x) => x.email === email);
    const old = resets.get(email);
    if (st && !(old && Date.now() - old.sent < 60 * 1000)) {
      const code = String(crypto.randomInt(0, 1000000)).padStart(6, "0");
      resets.set(email, { hash: sha256(code + ":" + email), exp: Date.now() + RESET_TTL, tries: 0, sent: Date.now() });
      sendMail(email, "পাসওয়ার্ড রিসেট কোড", resetMailHtml(st.name, code))
        .catch((e) => { console.error("reset mail failed:", e.message); resets.delete(email); });   // await kori na, jate email ache kina somoy dekhe bojha na jay
    }
    return json(res, 200, { ok: true, mail: true });
  }
  if (M === "POST" && p === "/api/student/reset") {
    const ip = clientIp(req);
    const b = await readJson(req);
    const email = str(b.email, 200).trim().toLowerCase();
    const code = str(b.code, 10).trim();
    const pass = str(b.password, 200);
    if (!/^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(email) || !/^\d{6}$/.test(code) || pass.length < 6) return json(res, 400, { error: "invalid_input" });
    const key = "rst|" + ip;
    if (limited(key, 10)) return json(res, 429, { error: "rate_limited" });
    const r = resets.get(email);
    if (!r || r.exp < Date.now()) { addFail(key); return json(res, 400, { error: "bad_code" }); }
    r.tries += 1;
    if (r.tries > 5) { resets.delete(email); addFail(key); return json(res, 400, { error: "bad_code" }); }
    if (!safeEq(r.hash, sha256(code + ":" + email))) { addFail(key); return json(res, 400, { error: "bad_code" }); }
    const st = state.students.find((x) => x.email === email);
    if (!st) { resets.delete(email); return json(res, 400, { error: "bad_code" }); }
    resets.delete(email);
    st.pinHash = await hashPin(pass); st.emailVerified = true;   // কোড ইমেইলেই এসেছে, তাই ইমেইল আসল
    state.rev += 1; st._rev = state.rev;
    revokeStudent(st.id, "pin_reset");
    fails.delete("stu|" + ip + "|" + email);
    await saveState();
    return json(res, 200, { ok: true });
  }

  if (M === "POST" && p === "/api/student/join") {
    const ip = clientIp(req);
    const b = await readJson(req);
    const name = str(b.name, 100).trim();
    const email = str(b.email, 200).trim().toLowerCase();
    const pin = str(b.pin, 200);
    if (!name || !/^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(email) || pin.length < 4) return json(res, 400, { error: "invalid_input" });
    const key = "stu|" + ip + "|" + email;
    if (limited(key)) return json(res, 429, { error: "rate_limited" });

    let student = null;
    for (let attempt = 0; attempt < 2 && !student; attempt++) {
      const s = state.students.find((x) => x.email === email);
      if (s) {
        if (s.pinHash && !(await verifyPin(email, s.pinHash, pin))) { addFail(key); return json(res, 401, { error: "bad_pin" }); }
        const upgrade = !s.pinHash || !s.pinHash.startsWith("pbkdf2$") ? await hashPin(pin) : null;
        const still = state.students.find((x) => x.id === s.id);
        if (!still) continue;
        still.name = name;
        if (upgrade) still.pinHash = upgrade;
        student = still;
      } else {
        if (limited("new|" + ip, 20)) return json(res, 429, { error: "rate_limited" });
        const pinHash = await hashPin(pin);
        if (state.students.some((x) => x.email === email)) continue;
        addFail("new|" + ip);
        student = { id: uid(), name, email, pinHash, joined: new Date().toISOString(), _rev: state.rev + 1 };
        state.students.push(student);
      }
    }
    if (!student) return json(res, 503, { error: "busy" });
    fails.delete(key);
    state.rev += 1;
    await saveState();
    const meta = reqMeta(req); recordLogin(student, meta, "login");
    revokeStudent(student.id, "other_device");        // ek account = ek device: purono device logout
    return json(res, 200, { token: await newSession("student", student.id, null, meta), role: "student", rev: state.rev, me: pubStudent(student), db: viewFor("student", student) });
  }

  if (M === "POST" && p === "/api/student/coupon") {
    const sess = getSession(req);
    if (!sess || sess.role !== "student") return json(res, 401, sessionBody(req));
    const key = "cpn|" + sess.studentId;
    if (limited(key, 15)) return json(res, 429, { error: "rate_limited" });
    const b = await readJson(req);
    const course = state.courses.find((c) => c.id === b.courseId);
    if (!course || course.draft === true) return json(res, 404, { error: "no_course" });
    const r = checkCoupon(b.code, course, sess.studentId);
    if (!r.ok) { addFail(key); return json(res, 200, { valid: false, error: r.error }); }
    return json(res, 200, { valid: true, code: r.code, discount: r.discount, final: r.final, price: r.price });
  }

  if (M === "POST" && p === "/api/student/progress") {
    const sess = getSession(req);
    if (!sess || sess.role !== "student") return json(res, 401, sessionBody(req));
    const key = "pg|" + sess.studentId;
    if (limited(key, 600)) return json(res, 429, { error: "rate_limited" });
    addFail(key);
    const b = await readJson(req);
    const classId = str(b.classId, 64), courseId = str(b.courseId, 64);
    const course = state.courses.find((c) => c.id === courseId);
    if (!course || !arr(course.chapters).some((ch) => arr(ch.classes).some((cl) => cl.id === classId))) return json(res, 400, { error: "bad_class" });
    let doc = state.progress.find((x) => x.studentId === sess.studentId);
    if (!doc) { doc = { id: sess.studentId, studentId: sess.studentId, done: {}, last: null }; state.progress.push(doc); }
    if (!isObj(doc.done)) doc.done = {};
    const now = new Date().toISOString();
    if (b.done === true) { if (doc.done[classId] || Object.keys(doc.done).length < 3000) doc.done[classId] = now; }
    else if (b.done === false) delete doc.done[classId];
    if (b.done !== false) doc.last = { courseId, classId, ts: now };
    saveStateSoon();
    return json(res, 200, { ok: true });
  }

  if (M === "POST" && p === "/api/robot/tts") {
    const sess = getSession(req);
    if (!sess) return json(res, 401, sessionBody(req));
    if (!GEMINI_KEY) return json(res, 503, { error: "ai_not_configured" });
    if (aiLimited("tts|" + (sess.studentId || sess.role || "x"), 150)) return json(res, 429, { error: "rate_limited" });
    const b = await readJson(req);
    const text = str(b.text, 240).replace(/[<>]/g, "").trim();
    const voice = TTS_VOICES.includes(b.voice) ? b.voice : "Kore";
    if (!text) return json(res, 400, { error: "bad_request" });
    const ck = voice + "|" + text; let pcm = ttsCache.get(ck);
    if (!pcm) { pcm = await geminiTts(text, voice); if (!pcm) return json(res, 503, { error: "tts_failed" }); ttsCache.set(ck, pcm); if (ttsCache.size > 150) ttsCache.delete(ttsCache.keys().next().value); }
    res.writeHead(200, { "Content-Type": "application/octet-stream", "Cache-Control": "private, max-age=86400", "Content-Length": pcm.length });
    return res.end(pcm);
  }

  if (M === "POST" && p === "/api/student/seen") {            // chat: "dekhechi" chinho (WhatsApp-er moto)
    const sess = getSession(req);
    if (!sess || sess.role !== "student") return json(res, 401, sessionBody(req));
    const b = await readJson(req), ids = new Set(arr(b.ids).slice(0, 200).map((x) => str(x, 80)));
    const newRev = state.rev + 1, now = new Date().toISOString(); let changed = false;
    for (const m of state.messages) if (ids.has(m.id) && m.studentId === sess.studentId && !m.toAll && !m.seenS && (m.from === "admin" || m.reply)) { m.seenS = now; m._rev = newRev; changed = true; }
    if (changed) { state.rev = newRev; saveStateSoon(); }
    return json(res, 200, { ok: true });
  }

  /* ---------- লগইন করা স্টুডেন্টের ইমেইল ভেরিফাই / বদল (কোড দিয়ে) ---------- */
  if (M === "POST" && (p === "/api/student/email-code" || p === "/api/student/email-verify")) {
    const sess = getSession(req);
    if (!sess || sess.role !== "student") return json(res, 401, sessionBody(req));
    const me = state.students.find((s) => s.id === sess.studentId);
    if (!me) return json(res, 401, { error: "session" });
    const b = await readJson(req);
    const ip = clientIp(req);
    if (p === "/api/student/email-code") {
      const email = str(b.email, 200).trim().toLowerCase();
      if (!/^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(email)) return json(res, 400, { error: "invalid_input" });
      if (!mailReady()) return json(res, 503, { error: "mail_off" });
      const key = "emc|" + me.id;
      if (limited(key, 6)) return json(res, 429, { error: "rate_limited" });
      if (state.students.some((x) => x.email === email && x.id !== me.id)) return json(res, 409, { error: "email_exists" });
      const old = emailChanges.get(me.id);
      if (old && old.email === email && Date.now() - old.sent < 60 * 1000) return json(res, 200, { ok: true, wait: true });
      addFail(key);
      const code = String(crypto.randomInt(0, 1000000)).padStart(6, "0");
      emailChanges.set(me.id, { email, hash: sha256("ec:" + code + ":" + email), exp: Date.now() + RESET_TTL, tries: 0, sent: Date.now() });
      try { await sendMail(email, "ইমেইল ভেরিফিকেশন কোড", signupMailHtml(me.name, code)); }
      catch (e) { console.error("email change mail failed:", e.message); emailChanges.delete(me.id); return json(res, 502, { error: "mail_failed" }); }
      return json(res, 200, { ok: true });
    }
    const code = str(b.code, 10).trim(), pass = str(b.password, 200);
    if (!/^\d{6}$/.test(code) || !pass) return json(res, 400, { error: "invalid_input" });
    const key = "emv|" + me.id;
    if (limited(key, 10)) return json(res, 429, { error: "rate_limited" });
    const r = emailChanges.get(me.id);
    if (!r || r.exp < Date.now()) { addFail(key); return json(res, 400, { error: "bad_code" }); }
    r.tries += 1;
    if (r.tries > 5) { emailChanges.delete(me.id); addFail(key); return json(res, 400, { error: "bad_code" }); }
    if (!safeEq(r.hash, sha256("ec:" + code + ":" + r.email))) { addFail(key); return json(res, 400, { error: "bad_code" }); }
    if (!(await verifyPin(me.email, me.pinHash, pass))) { addFail(key); return json(res, 401, { error: "bad_password" }); }
    if (state.students.some((x) => x.email === r.email && x.id !== me.id)) { emailChanges.delete(me.id); return json(res, 409, { error: "email_exists" }); }
    emailChanges.delete(me.id);
    me.email = r.email; me.emailVerified = true; me.pinHash = await hashPin(pass);
    state.rev += 1; me._rev = state.rev;
    await saveState();
    return json(res, 200, { ok: true, me: pubStudent(me) });
  }

  if (M === "POST" && p === "/api/student/sync") {
    const sess = getSession(req);
    if (!sess || sess.role !== "student") return json(res, 401, sessionBody(req));
    const me = state.students.find((s) => s.id === sess.studentId);
    if (!me) return json(res, 401, { error: "session" });
    const b = await readJson(req);
    const newRev = state.rev + 1;
    const accepted = [], rejected = [];
    const okId = (x) => isObj(x) && typeof x.id === "string" && x.id.length > 0 && x.id.length <= 64;
    let changed = false;

    for (const x of arr(b.payments).slice(0, 20)) {
      if (!okId(x)) continue;
      if (state.payments.some((q) => q.id === x.id)) { accepted.push(x.id); continue; }
      const course = state.courses.find((c) => c.id === x.courseId);
      if (x.studentId !== me.id || !course || course.draft === true) { rejected.push(x.id); continue; }
      let tx = str(x.transaction, 100).trim().toUpperCase();
      let amount = course.price, couponCode = "", discount = 0, status = "Pending";
      if (Number(course.price) <= 0) { tx = "FREE-ENROLL"; amount = 0; status = "Approved"; }   // free course: nijei enroll
      if (x.coupon && Number(course.price) > 0) {                                   // dam server-i hishab kore, client-er kotha biswas kori na
        const cr = checkCoupon(x.coupon, course, me.id);
        if (!cr.ok) { rejected.push(x.id); continue; }
        couponCode = cr.code; discount = cr.discount; amount = cr.final;
        if (amount <= 0) { status = "Approved"; if (!tx) tx = "COUPON-" + couponCode; }
      }
      if (!tx) { rejected.push(x.id); continue; }
      state.payments.push({ id: x.id, studentId: me.id, studentName: me.name, email: me.email, courseId: course.id, courseTitle: course.title,
        method: str(x.method, 30), transaction: tx, amount, couponCode, discount, status, date: new Date().toISOString(), _rev: newRev });
      accepted.push(x.id); changed = true;
    }
    for (const x of arr(b.messages).slice(0, 20)) {
      if (!okId(x)) continue;
      if (state.messages.some((q) => q.id === x.id)) { accepted.push(x.id); continue; }
      const text = str(x.message, 2000).trim();
      if (x.studentId !== me.id || !text || x.toAll === true) { rejected.push(x.id); continue; }
      state.messages.push({ id: x.id, studentId: me.id, studentName: me.name, email: me.email, message: text, date: new Date().toISOString(), reply: "", _rev: newRev });
      accepted.push(x.id); changed = true;
    }
    for (const x of arr(b.quizResults).slice(0, 20)) {
      if (!okId(x)) continue;
      if (state.quizResults.some((q) => q.id === x.id)) { accepted.push(x.id); continue; }
      const quiz = state.quizzes.find((q) => q.id === x.quizId);
      const total = quiz ? arr(quiz.questions).length : 0;
      if (x.studentId !== me.id || !quiz || !total) { rejected.push(x.id); continue; }
      const score = Math.min(total, Math.max(0, Math.floor(Number(x.score) || 0)));
      const percent = Math.round((score / total) * 100);
      state.quizResults.push({ id: x.id, studentId: me.id, quizId: quiz.id, score, total, percent, passed: percent >= 60, date: new Date().toISOString(), _rev: newRev });
      accepted.push(x.id); changed = true;
    }
    if (changed) { state.rev = newRev; await saveState(); }
    return json(res, 200, { accepted, rejected, rev: state.rev });
  }

  return json(res, 404, { error: "not_found" });
}

const server = http.createServer(async (req, res) => {
  try {
    if (!ready) {
      const u = String(req.url || "").split("?")[0];
      if (u.startsWith("/api/")) return json(res, 503, { error: "starting" });
      res.writeHead(503, { "Content-Type": "text/html; charset=utf-8", "Retry-After": "6", "Cache-Control": "no-store" });
      return res.end(STARTING_PAGE);
    }
    await route(req, res);
  }
  catch (e) {
    const status = e.status || 500;
    if (status === 500) console.error(e);
    if (!res.headersSent) json(res, status, { error: status === 413 ? "too_large" : status === 400 ? "bad_request" : "server_error" });
    else res.end();
  }
});
server.requestTimeout = 0;       // boro video upload-er jonno
server.headersTimeout = 60000;

async function init() {
  if (!MONGODB_URI) throw new Error("MONGODB_URI environment variable set kora nei (Render > Environment-e dite hobe)");
  mongoose.set("strictQuery", true);
  await mongoose.connect(MONGODB_URI, { serverSelectionTimeoutMS: 15000 });
  dbh = mongoose.connection.db;
  bucket = new mongoose.mongo.GridFSBucket(dbh, { bucketName: "media" });

  if (await dbh.collection("settings").findOne({ _id: "main" })) {
    state = normalizeState(await loadFromCollections());
    const sn = snapshot();              // ja DB-te ache seta "last saved" hishebe dhoro
    for (const name of COLS) lastSaved[name] = new Map([...sn.snap[name]].map(([id, v]) => [id, v.js]));
    lastSettings = sn.settingsJs;
  } else {
    // Prothom bar: aager ek-document ("app") thakle seta, na hole purono db.json, na hole default
    let seed = null;
    const legacy = await dbh.collection("app").findOne({ _id: "db" });
    if (legacy) { try { seed = JSON.parse(legacy.json); console.log("purono 'app' data alada collection-e bhag kora hocche"); } catch {} }
    if (!seed && fs.existsSync(DB_FILE)) { try { seed = JSON.parse(fs.readFileSync(DB_FILE, "utf8")); console.log("db.json MongoDB-te import hocche"); } catch {} }
    state = normalizeState(seed || defaults());
    await saveState();
  }
  let sdoc = await dbh.collection("sessions").findOne({ _id: "all" });
  if (!sdoc) sdoc = await dbh.collection("app").findOne({ _id: "sessions" });   // purono login-o rakho
  try { sessions = sdoc ? JSON.parse(sdoc.json) : {}; } catch { sessions = {}; }
  try { const ldoc = await dbh.collection("app").findOne({ _id: "loginlog" }); loginLog = ldoc ? JSON.parse(ldoc.json) : []; } catch { loginLog = []; }
  purgeLoginLog();
  ready = true;
  console.log("Database: MongoDB connected");
}
async function startWithRetry() {
  for (;;) {
    try { await init(); return; }
    catch (e) {
      lastDbError = e.message; console.error("MongoDB connect hoyni:", e.message, "- 5 second pore abar chesta korbo");
      try { await mongoose.disconnect(); } catch {}
      await new Promise((r) => setTimeout(r, 5000));
    }
  }
}

// Age port khulbe (Render port scan pass korbe), tarpor MongoDB connect hobe.
server.listen(PORT, HOST, () => {
  console.log(`HSC PrepHub running on port ${PORT}`);
  startWithRetry();
});
