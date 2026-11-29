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
    payments: [], messages: [], quizzes: [], quizResults: [], coupons: [], progress: [], games: [],
    numbers: { bkash: "01700000000", nagad: "01800000000" }
  };
}
function normalizeState(d) {
  if (!isObj(d)) d = defaults();
  ["students", "courses", "notices", "payments", "messages", "quizzes", "quizResults", "coupons", "progress", "games"].forEach((k) => { if (!Array.isArray(d[k])) d[k] = []; });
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
const COLS = ["students", "courses", "notices", "payments", "messages", "quizzes", "quizResults", "coupons", "progress", "admins", "games"];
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
  const settings = { _id: "main", rev: state.rev, numbers: state.numbers, theme: state.theme };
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
  const d = { rev: st.rev, adminUser: st?.adminUser, adminPassHash: st?.adminPassHash, numbers: st?.numbers, theme: st?.theme };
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
async function newSession(role, studentId, adminId) {
  const token = crypto.randomBytes(32).toString("hex");
  sessions[sha256(token)] = { role, studentId: studentId || null, adminId: adminId || null, exp: Date.now() + SESSION_MS };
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
const THEMES = ["violet", "ocean", "emerald", "rose", "sunset", "slate", "glass"];

/* ---------- media (base64 video -> file) ---------- */
const EXT = { "video/mp4": "mp4", "video/webm": "webm", "video/ogg": "ogv", "video/quicktime": "mov", "video/x-matroska": "mkv",
  "application/pdf": "pdf", "image/png": "png", "image/jpeg": "jpg", "image/gif": "gif", "image/webp": "webp" };
const MIME = { mp4: "video/mp4", webm: "video/webm", ogv: "video/ogg", mov: "video/quicktime", mkv: "video/x-matroska",
  pdf: "application/pdf", png: "image/png", jpg: "image/jpeg", gif: "image/gif", webp: "image/webp" };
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
  const approved = new Set(me ? state.payments.filter((p) => p.studentId === me.id && p.status === "Approved").map((p) => p.courseId) : []);
  const draftIds = new Set(state.courses.filter((c) => c.draft === true).map((c) => c.id));   // draft course student-ke pathano hoy na
  const courses = state.courses.filter((c) => c.draft !== true).map((c) => {
    if (Number(c.price) <= 0 || approved.has(c.id)) return c;
    const copy = JSON.parse(JSON.stringify(c)); // lock kora course-er paid class-er source pathano hoy na
    arr(copy.chapters).forEach((ch) => arr(ch.classes).forEach((cl) => { if (!cl.isFree) { cl.videoSource = ""; cl.pdfs = []; } }));
    return copy;
  });
  const mine = (k) => (me ? state[k].filter((x) => x.studentId === me.id) : []);
  return {
    adminUser: "", courses, notices: state.notices, quizzes: state.quizzes.filter((q) => !draftIds.has(q.courseId)), games: state.games.filter((g) => g.draft !== true), numbers: state.numbers, theme: state.theme,
    students: me ? [pubStudent(me)] : [], payments: mine("payments"), messages: mine("messages"), quizResults: mine("quizResults"), progress: mine("progress")
  };
}
const pubStudent = (s) => ({ id: s.id, name: s.name, email: s.email, joined: s.joined });

/* ---------- admin state merge ---------- */
function mergeShared(serverList, clientList, baseRev, newRev, replace) {
  const byId = new Map(serverList.map((x) => [x.id, x]));
  const seen = new Set(), out = [];
  for (const it of clientList) {
    if (!isObj(it) || typeof it.id !== "string" || seen.has(it.id)) continue;
    seen.add(it.id);
    const prev = byId.get(it.id);
    it._rev = prev ? prev._rev : newRev;
    out.push(it);
  }
  // admin-er load-er por je notun item (student-er) ashche, seta rekhe dao
  if (!replace) for (const s of serverList) if (!seen.has(s.id) && s._rev > baseRev) out.push(s);
  return out;
}
/* ---------- game set (card match / speed MCQ / hangman) ---------- */
const GAME_MIN = { match: 4, speed: 5, hangman: 3 };
function cleanGame(g) {
  if (!GAME_MIN[g.type]) return null;
  const out = { id: str(g.id, 64) || uid(), type: g.type, title: str(g.title, 120).trim(), draft: g.draft === true, items: [] };
  if (!out.title) return null;
  for (const x of arr(g.items).slice(0, 300)) {
    if (!isObj(x)) continue;
    if (g.type === "match") {
      const a = str(x.a, 120).trim(), b = str(x.b, 200).trim();
      if (a && b) out.items.push({ a, b });
    } else if (g.type === "hangman") {
      const word = str(x.word, 40).toUpperCase().replace(/[^A-Z]/g, "");
      if (word.length >= 3 && word.length <= 20) out.items.push({ word, hint: str(x.hint, 160).trim() });
    } else {
      const q = str(x.q, 300).trim();
      const options = arr(x.options).slice(0, 4).map((o) => str(o, 150).trim());
      const correct = Number(x.correct);
      if (q && options.length >= 2 && options.every(Boolean) && Number.isInteger(correct) && correct >= 0 && correct < options.length) out.items.push({ q, options, correct });
    }
  }
  return out.items.length >= GAME_MIN[g.type] ? out : null;
}

async function applyAdminState(inc, baseRev, replace, sess) {
  const perms = adminPerms(sess);                 // null = full access (owner / purono session)
  const can = (key) => !perms || perms[key];
  const newRev = state.rev + 1;

  if (can("courses")) state.courses = await walkMedia(arr(inc.courses).filter(isObj)); // async kaj age, tarpor sob sync
  if (can("notices")) state.notices = arr(inc.notices).filter(isObj).map((n) => { if (!n.id) n.id = uid(); return n; });
  if (can("quizzes")) state.quizzes = arr(inc.quizzes).filter(isObj);
  if (can("quizzes")) state.games = arr(inc.games).filter(isObj).slice(0, 200).map(cleanGame).filter(Boolean);   // gem set-o "quizzes" permission-e
  if (can("payments") && isObj(inc.numbers)) state.numbers = { bkash: str(inc.numbers.bkash, 40), nagad: str(inc.numbers.nagad, 40) };
  if (can("settings") && THEMES.includes(inc.theme)) state.theme = inc.theme;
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
  state.progress = state.progress.filter((p) => nowById.has(p.studentId));   // chole jawa student-er progress muchhe dao
  state.rev = newRev;
  await saveState();
}

/* ---------- HTTP ---------- */
function json(res, status, obj) {
  const body = JSON.stringify(obj);
  res.writeHead(status, { "Content-Type": "application/json; charset=utf-8", "Cache-Control": "no-store", "X-Content-Type-Options": "nosniff", "Content-Length": Buffer.byteLength(body) });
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
function serveIndex(req, res) {
  fs.readFile(INDEX_FILE, (err, buf) => {
    if (err) return json(res, 500, { error: "index_missing" });
    res.writeHead(200, { "Content-Type": "text/html; charset=utf-8", "Cache-Control": "no-cache", "X-Content-Type-Options": "nosniff" });
    res.end(req.method === "HEAD" ? undefined : buf);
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
const GEMINI_KEY = process.env.GEMINI_API_KEY || "";
const GEMINI_MODELS = [process.env.GEMINI_MODEL, "gemini-flash-latest", "gemini-3.6-flash", "gemini-2.5-flash", "gemini-flash-lite-latest"].filter(Boolean).filter((m, i, a) => a.indexOf(m) === i);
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

async function route(req, res) {
  const url = new URL(req.url, "http://localhost");
  const p = url.pathname, M = req.method;

  if ((M === "GET" || M === "HEAD") && (p === "/" || p === "/index.html")) return serveIndex(req, res);
  if ((M === "GET" || M === "HEAD") && p.startsWith("/media/")) return serveMedia(req, res, p);
  if (M === "GET" && p === "/favicon.ico") { res.writeHead(204); return res.end(); }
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
    return json(res, 200, { token: await newSession("student", student.id), role: "student", rev: state.rev, me: pubStudent(student), db: viewFor("student", student) });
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
    revokeStudent(student.id, "other_device");          // ek account = ek device
    return json(res, 200, { token: await newSession("student", student.id), role: "student", rev: state.rev, me: pubStudent(student), db: viewFor("student", student) });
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
    const count = Math.min(20, Math.max(3, parseInt(b.count, 10) || 10));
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
    const build = (withVideo) => [...(withVideo && yt ? [{ file_data: { file_uri: yt } }] : []), ...pdfParts, { text: prompt }];
    let withVideo = !!yt, text = "", usedModel = "", err = "ai_failed";
    for (const model of GEMINI_MODELS) {
      for (let attempt = 0; attempt < 2; attempt++) {
        let r;
        try {
          r = await postJson("https://generativelanguage.googleapis.com/v1beta/models/" + encodeURIComponent(model) + ":generateContent", { "x-goog-api-key": GEMINI_KEY },
            { contents: [{ role: "user", parts: build(withVideo) }], generationConfig: { responseMimeType: "application/json", temperature: 0.5, maxOutputTokens: 8192 } }, 120000);
        } catch (e) { console.error("gemini request failed:", e.message); err = "ai_failed"; break; }
        if (r.status === 400 && withVideo) { withVideo = false; continue; }      // video porte na parle video chhara abar try
        if (r.status === 401 || r.status === 403) return json(res, 502, { error: "ai_key" });
        if (r.status === 404) { err = "ai_model"; break; }                        // ei model nai -> porer model
        if (r.status === 429) { err = "ai_quota"; break; }                        // ei model-er free limit shesh -> porer model
        if (r.status >= 300) { console.error("gemini error", r.status, r.body.slice(0, 300)); err = "ai_failed"; break; }
        let j = null; try { j = JSON.parse(r.body); } catch {}
        if (j && j.promptFeedback && j.promptFeedback.blockReason) return json(res, 422, { error: "ai_blocked" });
        const cand = j && j.candidates && j.candidates[0];
        text = cand && cand.content ? arr(cand.content.parts).map((x) => (x && x.text) || "").join("") : "";
        usedModel = model; break;
      }
      if (text) break;
    }
    if (!text) return json(res, err === "ai_quota" ? 429 : 502, { error: err });
    const questions = parseAiQuestions(text, count);
    if (questions.length < 3) return json(res, 502, { error: "ai_bad_output" });
    return json(res, 200, { ok: true, questions, used: { video: withVideo && !!yt, pdf: pdfParts.length > 0, notes: !!notes }, model: usedModel });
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
    st.pinHash = await hashPin(pass);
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
    revokeStudent(student.id, "other_device");        // ek account = ek device: purono device logout
    return json(res, 200, { token: await newSession("student", student.id), role: "student", rev: state.rev, me: pubStudent(student), db: viewFor("student", student) });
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
      if (x.coupon) {                                   // dam server-i hishab kore, client-er kotha biswas kori na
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
      if (x.studentId !== me.id || !text) { rejected.push(x.id); continue; }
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
    if (!ready) return json(res, 503, { error: "starting" });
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
  ready = true;
  console.log("Database: MongoDB connected");
}
async function startWithRetry() {
  for (;;) {
    try { await init(); return; }
    catch (e) {
      console.error("MongoDB connect hoyni:", e.message, "- 10 second pore abar chesta korbo");
      try { await mongoose.disconnect(); } catch {}
      await new Promise((r) => setTimeout(r, 10000));
    }
  }
}

// Age port khulbe (Render port scan pass korbe), tarpor MongoDB connect hobe.
server.listen(PORT, HOST, () => {
  console.log(`HSC PrepHub running on port ${PORT}`);
  startWithRetry();
});
