const COUNT = 10000;
const LOOSE_SHARE = 0.035;
const FULL_FIGURES = new Set(['10K+', '50K+']);
const REFERENCE = '10K+';
const REST_ALPHA = 0.06;
const ALPHA_LEVELS = 6;
const FONT = '800 100px "Wix Madefor Text"';
const SQUEEZE = 0.82;
const INVERT = '#ffffff';
const MARK = '#e8191c';
const HEAT_LEVELS = 8;
const HOT = 0.5 / (HEAT_LEVELS - 1);
const HEAT_STOPS = [[0, [255, 186, 120]], [0.55, [255, 122, 26]], [1, [232, 25, 28]]];
const REACH = 90;
const COOL_MS = 520;
const RIPPLE_SPEED = 0.85;
const RIPPLE_BAND = 46;
const RIPPLE_LIFE = 1100;
const EMBERS = 2800;
const EMBER_LEVELS = 8;
const STREAK = 0.9;
const STREAK_MIN = 4;
const STREAK_MAX = 22;

const canvas = document.querySelector('.field');
const ctx = canvas.getContext('2d');
const markCanvas = document.querySelector('.field-mark');
const mark = markCanvas.getContext('2d');
const root = document.documentElement;
const sections = [...document.querySelectorAll('.panel')];
const stage = document.querySelector('.stage');
const header = document.querySelector('.top');
const railItems = [...document.querySelectorAll('.rail li')];
const railLinks = railItems.map((li) => li.querySelector('a'));
const railHead = document.querySelector('.rail-head');
const panels = [...document.querySelectorAll('.panel[data-figure]')];
const reduceMotion = matchMedia('(prefers-reduced-motion: reduce)');

const x = new Float32Array(COUNT);
const y = new Float32Array(COUNT);
const tx = new Float32Array(COUNT);
const ty = new Float32Array(COUNT);
const start = new Float32Array(COUNT);
const heat = new Float32Array(COUNT);
const ember = new Float32Array(COUNT);
const targetEmber = new Float32Array(COUNT);
const hue = new Float32Array(COUNT);
const glow = new Uint16Array(COUNT);
const sx = new Float32Array(COUNT);
const sy = new Float32Array(COUNT);
const fade = new Float32Array(COUNT).fill(1);
const targetFade = new Float32Array(COUNT).fill(1);
const level = new Uint8Array(COUNT);
const hot = new Uint16Array(COUNT);
const travel = new Uint8Array(COUNT);
const heatColors = Array.from({ length: HEAT_LEVELS }, (_, i) => heatColor(i / (HEAT_LEVELS - 1)));

let width = 0;
let height = 0;
let dpr = 1;
let radius = 1.6;
let figure = null;
let figureCount = 0;
let figureAt = 0;
let lastShift = 0;
let reel = false;
let pageW = 0;
let progress = 0;
let active = 0;
let running = false;
let last = 0;
let pointer = { x: -1e4, y: -1e4, active: false, moved: false };
let ripples = [];
let lastWheel = 0;
let wheelMag = 0;
let lastStep = -1e4;
let goal = -1;
const layouts = new Map();

function figureBox(text) {
  const box = width >= 900
    ? { x: width * 0.296, y: height * 0.215, w: width * 0.654, h: height * 0.41 }
    : { x: width * 0.05, y: height * 0.16, w: width * 0.9, h: height * 0.4 };
  const copy = panels.find((p) => p.dataset.figure === text)?.querySelector('.copy');
  if (!copy) return box;
  const room = copy.offsetTop - box.y - Math.max(24, height * 0.04);
  const floor = height * 0.16;
  if (room >= box.h) return box;
  if (room > floor) return { ...box, h: room };
  const top = header.offsetHeight + 8;
  const h = copy.offsetTop - 24 - top;
  return h > floor ? { ...box, y: top, h } : null;
}

function heatColor(t) {
  let i = 1;
  while (i < HEAT_STOPS.length - 1 && t > HEAT_STOPS[i][0]) i++;
  const [a, ca] = HEAT_STOPS[i - 1];
  const [b, cb] = HEAT_STOPS[i];
  const k = (t - a) / (b - a);
  return `rgb(${ca.map((c, j) => Math.round(c + (cb[j] - c) * k)).join(',')})`;
}

function rand(seed) {
  let s = seed >>> 0;
  return () => {
    s = (s + 0x6d2b79f5) >>> 0;
    let t = s;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

function glyphMask(text, box) {
  const w = Math.max(1, Math.round(box.w));
  const h = Math.max(1, Math.round(box.h));
  const off = document.createElement('canvas');
  off.width = w;
  off.height = h;
  const g = off.getContext('2d', { willReadFrequently: true });
  g.font = FONT;
  g.letterSpacing = '-4px';
  const m = g.measureText(text);
  const gw = m.actualBoundingBoxLeft + m.actualBoundingBoxRight;
  const gh = m.actualBoundingBoxAscent + m.actualBoundingBoxDescent;
  const scale = Math.min(w / (gw * SQUEEZE), h / gh);
  g.font = `800 ${100 * scale}px "Wix Madefor Text"`;
  g.letterSpacing = `${-4 * scale}px`;
  const n = g.measureText(text);
  const nw = (n.actualBoundingBoxLeft + n.actualBoundingBoxRight) * SQUEEZE;
  const base = (h - (n.actualBoundingBoxAscent + n.actualBoundingBoxDescent)) / 2 + n.actualBoundingBoxAscent;
  g.setTransform(SQUEEZE, 0, 0, 1, 0, 0);
  g.fillText(text, (w - nw) / 2 / SQUEEZE + n.actualBoundingBoxLeft, base);
  g.setTransform(1, 0, 0, 1, 0, 0);
  const data = g.getImageData(0, 0, w, h).data;
  const inside = (px, py) => {
    const ix = px | 0;
    const iy = py | 0;
    if (ix < 0 || iy < 0 || ix >= w || iy >= h) return false;
    return data[(iy * w + ix) * 4 + 3] > 127;
  };
  let area = 0;
  let minX = w;
  let maxX = 0;
  let minY = h;
  let maxY = 0;
  for (let i = 3, p = 0; i < data.length; i += 4, p++) {
    if (data[i] <= 127) continue;
    area++;
    const px = p % w;
    const py = (p / w) | 0;
    if (px < minX) minX = px;
    if (px > maxX) maxX = px;
    if (py < minY) minY = py;
    if (py > maxY) maxY = py;
  }
  const outside = (px, py) => px < minX || px > maxX || py < minY || py > maxY;
  return { inside, outside, area, w, h, minX, maxX, minY, maxY };
}

function gridPoints(mask, step, random) {
  const jitter = step * 0.05;
  const pts = [];
  for (let gy = step / 2; gy < mask.h; gy += step) {
    for (let gx = step / 2; gx < mask.w; gx += step) {
      if (mask.inside(gx, gy)) pts.push([gx + (random() - 0.5) * jitter, gy + (random() - 0.5) * jitter]);
    }
  }
  return pts;
}

function figureLayout(text) {
  const key = `${text}|${width}x${height}`;
  if (layouts.has(key)) return layouts.get(key);
  const box = figureBox(text);
  const blank = () => {
    const layout = { ...restLayout(), step: 0 };
    layouts.set(key, layout);
    return layout;
  };
  if (!box) return blank();
  const mask = glyphMask(text, box);
  const random = rand(text.length * 7919 + Math.round(width) * 31 + Math.round(height));
  const full = FULL_FIGURES.has(text);
  const pitch = full ? 0 : figureLayout(REFERENCE).step;
  const visible = full ? COUNT : Math.min(COUNT, Math.round(mask.area / (pitch * pitch) / (1 - LOOSE_SHARE)));
  const loose = Math.round(visible * LOOSE_SHARE);
  const held = visible - loose;
  if (mask.area < Math.max(1, held)) return blank();
  let step = Math.sqrt(mask.area / held);
  let pts = [];
  for (let attempt = 0; attempt < 6; attempt++) {
    pts = gridPoints(mask, step, random);
    if (!pts.length) break;
    if (pts.length <= held && pts.length >= held * 0.985) break;
    step *= Math.sqrt(pts.length / held) * (pts.length > held ? 1.002 : 0.998);
  }
  while (pts.length > held) pts.splice((random() * pts.length) | 0, 1);
  while (pts.length < held) {
    const px = random() * mask.w;
    const py = random() * mask.h;
    if (mask.inside(px, py)) pts.push([px, py]);
  }
  const span = mask.maxX - mask.minX;
  const dirs = [[1, 0], [-1, 0], [0, 1], [0, -1], [1, 1], [1, -1], [-1, 1], [-1, -1]];
  for (const p of pts) {
    if (random() > 0.32) continue;
    let ox = 0;
    let oy = 0;
    for (const [dx, dy] of dirs) {
      if (!mask.inside(p[0] + dx * step, p[1] + dy * step)) {
        ox += dx;
        oy += dy;
      }
    }
    const len = Math.hypot(ox, oy);
    if (!len) continue;
    const d = step * (0.5 + random() * random() * 2.5);
    p[0] += (ox / len) * d;
    p[1] += (oy / len) * d;
  }
  const strays = [];
  const left = pts.filter((p) => p[0] < mask.minX + span * 0.18);
  const right = pts.filter((p) => p[0] > mask.maxX - span * 0.22);
  for (let tries = 0; strays.length < loose && tries < loose * 500; tries++) {
    const r = random();
    const side = r < 0.45 ? left : r < 0.8 ? right : pts;
    const pool = side.length ? side : pts;
    const [ax, ay] = pool[(random() * pool.length) | 0];
    const angle = r < 0.45 ? Math.PI + (random() - 0.5) * 1.8 : r < 0.8 ? -0.35 + random() * 1.9 : random() * Math.PI * 2;
    const dist = step * (1 + -Math.log(1 - random()) * 11);
    const px = ax + Math.cos(angle) * dist;
    const py = ay + Math.sin(angle) * dist;
    if (!mask.outside(px, py)) continue;
    if (py < mask.minY - mask.h * 0.2 || py > mask.maxY + mask.h * 0.14) continue;
    if (box.x + px < 4 || box.x + px > width - 4) continue;
    strays.push([px, py]);
  }
  while (strays.length < loose) strays.push([mask.maxX + step * (2 + random() * 6), mask.minY + random() * (mask.maxY - mask.minY)]);
  const all = [[mask.maxX + step * 5, mask.minY + (mask.maxY - mask.minY) * 0.38], ...pts.slice(0, held - 1), ...strays];
  const rest = restLayout().points;
  const out = new Float32Array(COUNT * 2);
  for (let i = 0; i < COUNT; i++) {
    if (i < visible) {
      out[i * 2] = box.x + all[i][0];
      out[i * 2 + 1] = box.y + all[i][1];
    } else {
      out[i * 2] = rest[i * 2];
      out[i * 2 + 1] = rest[i * 2 + 1];
    }
  }
  const layout = { points: out, radius: Math.min(2.8, Math.max(dpr >= 2 ? 0.55 : 0.7, step * 0.34)), alpha: 1, faintFrom: visible, step };
  layouts.set(key, layout);
  return layout;
}

function keyOf(p) {
  if (p.dataset.figure) return p.dataset.figure;
  return p.dataset.field ? `~${p.dataset.field}` : null;
}

function layoutFor(key) {
  if (!key) return restLayout();
  return key.startsWith('~') ? emberLayout(key) : figureLayout(key);
}

function boxOf(panel, ...els) {
  const origin = panel.getBoundingClientRect();
  const range = document.createRange();
  const r = { x0: Infinity, y0: Infinity, x1: -Infinity, y1: -Infinity };
  for (const el of els) {
    range.selectNodeContents(el);
    const b = range.getBoundingClientRect();
    r.x0 = Math.min(r.x0, b.left - origin.left);
    r.y0 = Math.min(r.y0, b.top - origin.top);
    r.x1 = Math.max(r.x1, b.right - origin.left);
    r.y1 = Math.max(r.y1, b.bottom - origin.top);
  }
  return r;
}

function gap(b, px, py) {
  const dx = Math.max(b.x0 - px, 0, px - b.x1);
  const dy = Math.max(b.y0 - py, 0, py - b.y1);
  return Math.hypot(dx, dy);
}

function emberLayout(key) {
  const panel = sections.find((p) => keyOf(p) === key);
  const lift = reel || key !== '~contact' ? 0 : Math.max(0, innerHeight - panel.offsetHeight);
  const cacheKey = `${key}|${width}x${height}|${reel}|${lift}|${panel.offsetHeight}`;
  if (layouts.has(cacheKey)) return layouts.get(cacheKey);
  const random = rand(key.length * 104729 + Math.round(width) * 7 + Math.round(height));
  const rest = restLayout().points;
  const out = Float32Array.from(rest);
  const glowTo = new Float32Array(COUNT);
  const total = Math.round(EMBERS * Math.min(1, Math.sqrt((width * height) / (1536 * 1024))));
  const hues = new Float32Array(COUNT);
  const top = header.offsetHeight + 8;
  const bottom = height - parseFloat(getComputedStyle(root).getPropertyValue('--rail')) - 8;
  const place = (i, px, py, t, a) => {
    out[i * 2] = px;
    out[i * 2 + 1] = py;
    hues[i] = Math.min(1, Math.max(0, t));
    glowTo[i] = a;
  };
  if (key === '~contact') {
    const text = boxOf(panel, ...panel.querySelectorAll('h2, .mail, .profiles'));
    const foot = boxOf(panel, panel.querySelector('.foot'));
    for (const b of [text, foot]) {
      b.y0 += lift;
      b.y1 += lift;
    }
    const quota = Math.round(total * 0.32);
    let n = 0;
    for (let tries = 0; n < quota && tries < quota * 400; tries++) {
      const px = random() * width;
      const py = top + random() * (bottom - top);
      const d = gap(text, px, py);
      if (d < 6 || gap(foot, px, py) < 10) continue;
      if (random() > Math.min(1, d / 56)) continue;
      if (random() > Math.exp(-d / 90)) continue;
      place(n++, px, py, 1 - d / 300, 0.15 + 0.45 * Math.exp(-d / 120));
    }
    const layout = { points: out, radius: 1.2, alpha: 0, faintFrom: n, ember: glowTo, hue: hues, step: 0 };
    layouts.set(cacheKey, layout);
    return layout;
  }
  const cols = boxOf(panel, panel.querySelector('.cols'));
  const bandTop = cols.y1 + 32;
  const band = bottom - bandTop;
  for (let i = 0; i < total; i++) {
    const px = width * Math.sqrt(random());
    if (reel && band > 80) {
      place(i, px, bandTop + band * (random() + random()) / 2, px / width, 0.3 + 0.5 * random());
    } else {
      place(i, px, random() * height, px / width, 0.1 + 0.1 * random());
    }
  }
  const layout = { points: out, radius: 1.2, alpha: 0, faintFrom: total, ember: glowTo, hue: hues, step: 0 };
  layouts.set(cacheKey, layout);
  return layout;
}

function restLayout() {
  const key = `rest|${width}x${height}`;
  if (layouts.has(key)) return layouts.get(key);
  const random = rand(4242 + Math.round(width) + Math.round(height) * 13);
  const out = new Float32Array(COUNT * 2);
  for (let i = 0; i < COUNT; i++) {
    out[i * 2] = random() * width;
    out[i * 2 + 1] = random() * height;
  }
  const layout = { points: out, radius: 1, alpha: REST_ALPHA, faintFrom: COUNT };
  layouts.set(key, layout);
  return layout;
}

function shift() {
  return reel && figureCount ? figureAt * pageW - progress : 0;
}

function setFigure(text, { instant = false, stagger = 320 } = {}) {
  if (text === figure && !instant) return;
  figure = text;
  const layout = layoutFor(text);
  figureCount = text ? layout.faintFrom : 0;
  figureAt = text ? sections.findIndex((p) => keyOf(p) === text) : 0;
  lastShift = shift();
  const now = performance.now();
  const snap = instant || reduceMotion.matches;
  const random = rand(now | 0);
  for (let i = 0; i < COUNT; i++) {
    tx[i] = layout.points[i * 2];
    ty[i] = layout.points[i * 2 + 1];
    targetFade[i] = i < layout.faintFrom ? layout.alpha : REST_ALPHA;
    targetEmber[i] = layout.ember ? layout.ember[i] : 0;
    if (layout.ember && layout.ember[i]) hue[i] = layout.hue[i];
    if (snap) fade[i] = targetFade[i];
    if (snap) ember[i] = targetEmber[i];
    if (snap) {
      x[i] = tx[i] + (i < figureCount ? lastShift : 0);
      y[i] = ty[i];
      travel[i] = 0;
    } else {
      start[i] = now + random() * stagger;
      travel[i] = 1;
    }
  }
  radius = layout.radius;
  wake();
}

function sizeCanvases(w, h) {
  for (const c of [canvas, markCanvas]) {
    c.width = Math.round(w * dpr);
    c.height = Math.round(h * dpr);
  }
}

function resize() {
  const nextDpr = Math.min(window.devicePixelRatio || 1, 2);
  const w = window.innerWidth;
  const h = window.innerHeight;
  const toolbarOnly = matchMedia('(pointer: coarse)').matches && w === width && nextDpr === dpr && Math.abs(h - height) < 160;
  dpr = nextDpr;
  sizeCanvases(w, h);
  if (toolbarOnly) {
    if (figure === '~contact') {
      figure = undefined;
      setFigure('~contact');
    }
    draw();
    return;
  }
  width = w;
  height = h;
  layouts.clear();
  arrange();
  const current = figure;
  figure = undefined;
  setFigure(current, { instant: true });
}

function fitsReel() {
  if (innerWidth < 900 || innerHeight < 560) return false;
  root.classList.add('reel');
  root.style.setProperty('--w', `${root.clientWidth}px`);
  const fits = sections.every((p) => p.scrollHeight <= p.clientHeight + 1);
  root.classList.remove('reel');
  return fits;
}

function arrange() {
  const at = reel ? progress / pageW : active;
  const was = reel;
  reel = fitsReel();
  root.classList.toggle('reel', reel);
  root.classList.toggle('snap', reel);
  goal = -1;
  if (reel) addEventListener('wheel', onWheel, { passive: false });
  else removeEventListener('wheel', onWheel);
  pageW = root.clientWidth;
  root.style.setProperty('--w', `${pageW}px`);
  root.style.setProperty('--track', `${(sections.length - 1) * pageW}px`);
  if (reel) {
    scrollTo({ top: at * pageW, behavior: 'instant' });
  } else if (was) {
    sections[Math.round(at)].scrollIntoView({ behavior: 'instant' });
  }
  const max = Math.max(1, root.scrollHeight - innerHeight);
  railItems.forEach((li, i) => {
    const t = reel ? i / (sections.length - 1) : Math.min(1, sections[i].offsetTop / max);
    li.style.setProperty('--at', t.toFixed(4));
  });
  update();
}

function update() {
  let frac;
  if (reel) {
    const track = (sections.length - 1) * pageW;
    progress = Math.min(track, Math.max(0, scrollY));
    stage.scrollLeft = progress;
    if (goal >= 0 && Math.abs(progress - goal * pageW) < 1) goal = -1;
    active = Math.min(sections.length - 1, Math.floor((progress + pageW / 2) / pageW));
    frac = progress / track;
  } else {
    progress = 0;
    goal = -1;
    const mid = innerHeight / 2;
    const i = sections.findIndex((p) => {
      const r = p.getBoundingClientRect();
      return r.top <= mid && r.bottom > mid;
    });
    active = i < 0 ? (scrollY > 0 ? sections.length - 1 : 0) : i;
    frac = Math.min(1, scrollY / Math.max(1, root.scrollHeight - innerHeight));
    header.classList.toggle('solid', scrollY > 2);
    const probe = header.offsetHeight / 2;
    const under = sections.find((p) => {
      const r = p.getBoundingClientRect();
      return r.top <= probe && r.bottom > probe;
    });
    header.dataset.tone = under?.classList.contains('dark') ? 'dark' : 'light';
  }
  railHead.style.setProperty('--p', frac.toFixed(4));
  railLinks.forEach((a, i) => a.setAttribute('aria-current', String(i === active)));
  setFigure(keyOf(sections[active]));
  wake();
}

function here() {
  return goal >= 0 ? goal : Math.round(progress / pageW);
}

function go(i) {
  if (reel) goal = i;
  const top = reel ? i * pageW : sections[i].offsetTop;
  scrollTo({ top, behavior: reduceMotion.matches ? 'instant' : 'smooth' });
}

function loupe(i) {
  if (!pointer.active) return radius;
  const dx = x[i] - pointer.x;
  const dy = y[i] - pointer.y;
  const d2 = dx * dx + dy * dy;
  if (d2 >= REACH * REACH) return radius;
  const f = 1 - Math.sqrt(d2) / REACH;
  return radius * (1 + 1.2 * f * f);
}

function alphaLevel(i) {
  return Math.round(((fade[i] - REST_ALPHA) / (1 - REST_ALPHA)) * (ALPHA_LEVELS - 1));
}

function drawDot(c, i) {
  const r = loupe(i);
  c.moveTo(x[i] + r, y[i]);
  c.arc(x[i], y[i], r, 0, Math.PI * 2);
}

function draw() {
  for (const c of [ctx, mark]) {
    c.setTransform(1, 0, 0, 1, 0, 0);
    c.clearRect(0, 0, canvas.width, canvas.height);
    c.setTransform(dpr, 0, 0, dpr, 0, 0);
  }
  let hotCount = 0;
  for (let i = 1; i < COUNT; i++) {
    if (heat[i] >= HOT) hot[hotCount++] = i;
    level[i] = Math.max(0, Math.min(ALPHA_LEVELS - 1, alphaLevel(i)));
  }
  ctx.fillStyle = INVERT;
  ctx.strokeStyle = INVERT;
  ctx.lineCap = 'round';
  ctx.lineWidth = radius * 1.6;
  for (let lv = 0; lv < ALPHA_LEVELS; lv++) {
    ctx.globalAlpha = REST_ALPHA + ((1 - REST_ALPHA) * lv) / (ALPHA_LEVELS - 1);
    ctx.beginPath();
    let streaking = false;
    for (let i = 1; i < COUNT; i++) {
      if (level[i] !== lv) continue;
      if (sx[i] || sy[i]) streaking = true;
      else drawDot(ctx, i);
    }
    ctx.fill();
    if (!streaking) continue;
    ctx.beginPath();
    for (let i = 1; i < COUNT; i++) {
      if (level[i] !== lv || !(sx[i] || sy[i])) continue;
      ctx.moveTo(x[i] - sx[i], y[i] - sy[i]);
      ctx.lineTo(x[i], y[i]);
    }
    ctx.stroke();
  }
  let glowCount = 0;
  for (let i = 1; i < COUNT; i++) if (ember[i] >= 0.5 / EMBER_LEVELS) glow[glowCount++] = i;
  if (glowCount) {
    for (let h = 0; h < HEAT_LEVELS; h++) {
      mark.fillStyle = heatColors[h];
      for (let a = 1; a <= EMBER_LEVELS; a++) {
        mark.globalAlpha = a / EMBER_LEVELS;
        mark.beginPath();
        let any = false;
        for (let k = 0; k < glowCount; k++) {
          const i = glow[k];
          if (Math.round(hue[i] * (HEAT_LEVELS - 1)) !== h) continue;
          if (Math.round(ember[i] * EMBER_LEVELS) !== a) continue;
          drawDot(mark, i);
          any = true;
        }
        if (any) mark.fill();
      }
    }
  }
  if (hotCount) {
    for (let lv = 1; lv < HEAT_LEVELS; lv++) {
      mark.fillStyle = heatColors[lv];
      mark.beginPath();
      for (let k = 0; k < hotCount; k++) {
        const i = hot[k];
        if (Math.round(heat[i] * (HEAT_LEVELS - 1)) !== lv) continue;
        drawDot(mark, i);
      }
      mark.globalAlpha = 0.9 * Math.min(1, lv / 3);
      mark.fill();
    }
  }
  mark.globalAlpha = Math.min(1, fade[0] * 1.6);
  mark.fillStyle = MARK;
  mark.beginPath();
  mark.arc(x[0], y[0], Math.max(loupe(0) * 1.15, 2.2), 0, Math.PI * 2);
  mark.fill();
}

function frame(now) {
  const dt = Math.min(64, now - (last || now));
  last = now;
  const ease = 1 - Math.exp(-dt / 170);
  const cool = Math.exp(-dt / COOL_MS);
  const reach2 = REACH * REACH;
  const warm = pointer.active && pointer.moved;
  pointer.moved = false;
  ripples = ripples.filter((r) => now - r.t0 < RIPPLE_LIFE);
  const rings = ripples.map((r) => {
    const age = now - r.t0;
    return { x: r.x, y: r.y, at: age * RIPPLE_SPEED, amp: 14 * (1 - age / RIPPLE_LIFE) ** 2 };
  });
  const s = shift();
  const ride = s - lastShift;
  lastShift = s;
  const streaks = !reduceMotion.matches;
  let moving = rings.length > 0 || ride !== 0;
  for (let i = 0; i < COUNT; i++) {
    const rides = i < figureCount;
    if (rides) x[i] += ride;
    const ox = x[i];
    const oy = y[i];
    const gx = rides ? tx[i] + s : tx[i];
    sx[i] = 0;
    sy[i] = 0;
    if (now >= start[i]) {
      const dx = gx - x[i];
      const dy = ty[i] - y[i];
      if (dx * dx + dy * dy > 0.04) {
        x[i] += dx * ease;
        y[i] += dy * ease;
        if (dx * dx + dy * dy < 16) travel[i] = 0;
        if (streaks && rides && travel[i] && (dx * dx + dy * dy) * ease * ease > STREAK_MIN * STREAK_MIN) {
          const len = Math.hypot(dx, dy) * ease * STREAK;
          const k = Math.min(len, STREAK_MAX) / Math.hypot(dx, dy);
          sx[i] = dx * k;
          sy[i] = dy * k;
        }
      } else {
        x[i] = gx;
        y[i] = ty[i];
        travel[i] = 0;
      }
    } else {
      moving = true;
    }
    const df = targetFade[i] - fade[i];
    if (Math.abs(df) > 0.005) {
      fade[i] += df * ease;
      moving = true;
    } else {
      fade[i] = targetFade[i];
    }
    const dg = targetEmber[i] - ember[i];
    if (Math.abs(dg) > 0.005) {
      ember[i] += dg * ease;
      moving = true;
    } else {
      ember[i] = targetEmber[i];
    }
    if (heat[i] > 0.01) {
      heat[i] *= cool;
      moving = true;
    } else {
      heat[i] = 0;
    }
    if (pointer.active) {
      const px = x[i] - pointer.x;
      const py = y[i] - pointer.y;
      const d2 = px * px + py * py;
      if (d2 < reach2 && d2 > 0.01) {
        const d = Math.sqrt(d2);
        const f = 1 - d / REACH;
        const push = f * 7;
        x[i] += (px / d) * push;
        y[i] += (py / d) * push;
        if (warm && f > heat[i]) heat[i] = f;
      }
    }
    for (const ring of rings) {
      const rx = x[i] - ring.x;
      const ry = y[i] - ring.y;
      const d = Math.sqrt(rx * rx + ry * ry);
      const off = Math.abs(d - ring.at);
      if (off >= RIPPLE_BAND || d < 0.01) continue;
      const f = 1 - off / RIPPLE_BAND;
      x[i] += (rx / d) * ring.amp * f;
      y[i] += (ry / d) * ring.amp * f;
      const h = f * Math.min(1, ring.amp / 8);
      if (h > heat[i]) heat[i] = h;
    }
    const mx = x[i] - ox;
    const my = y[i] - oy;
    if (mx * mx + my * my > 0.0025) moving = true;
  }
  draw();
  if (moving) {
    requestAnimationFrame(frame);
  } else {
    running = false;
    last = 0;
  }
}

function wake() {
  if (running) return;
  running = true;
  requestAnimationFrame(frame);
}

function scatterFromRest() {
  const rest = restLayout();
  x.set(rest.points.filter((_, i) => i % 2 === 0));
  y.set(rest.points.filter((_, i) => i % 2 === 1));
  fade.fill(0.35);
}

function watchScroll() {
  addEventListener('scroll', update, { passive: true });
  addEventListener('pagehide', () => {
    try {
      sessionStorage.setItem('scroll', JSON.stringify({ reel, y: scrollY }));
    } catch {}
  });
  stage.addEventListener('scroll', () => {
    if (!reel || Math.abs(stage.scrollLeft - progress) < 1) return;
    const i = Math.min(sections.length - 1, Math.floor(stage.scrollLeft / pageW + 0.5));
    stage.scrollLeft = progress;
    go(i);
  });
  addEventListener('scrollend', () => {
    goal = -1;
  });
  addEventListener('keydown', (e) => {
    if (!reel || e.altKey || e.ctrlKey || e.metaKey || e.shiftKey) return;
    const step = e.key === 'ArrowRight' ? 1 : e.key === 'ArrowLeft' ? -1 : 0;
    if (!step) return;
    e.preventDefault();
    go(Math.min(sections.length - 1, Math.max(0, here() + step)));
  });
  addEventListener('click', (e) => {
    const a = e.target.closest('a[href^="#"]');
    if (!a || !reel) return;
    const i = sections.findIndex((p) => `#${p.id}` === a.hash);
    if (i < 0) return;
    e.preventDefault();
    go(i);
    history.replaceState(null, '', a.hash);
    sections[i].focus({ preventScroll: true });
  });
  addEventListener('focusin', (e) => {
    if (!reel || e.target.matches('.panel')) return;
    const i = sections.indexOf(e.target.closest('.panel'));
    if (i >= 0 && i !== here()) go(i);
  });
}

function onWheel(e) {
  if (e.ctrlKey || Math.abs(e.deltaX) <= Math.abs(e.deltaY)) return;
  e.preventDefault();
  const mag = Math.abs(e.deltaX);
  const fresh = e.timeStamp - lastWheel > 250 || (e.timeStamp - lastStep > 400 && mag > 20 && mag > wheelMag * 2);
  lastWheel = e.timeStamp;
  wheelMag = mag;
  if (!fresh) return;
  lastStep = e.timeStamp;
  go(Math.min(sections.length - 1, Math.max(0, here() + Math.sign(e.deltaX))));
}

function savedScroll() {
  const nav = performance.getEntriesByType('navigation')[0]?.type;
  if (nav !== 'reload' && nav !== 'back_forward') return null;
  try {
    const saved = JSON.parse(sessionStorage.getItem('scroll') || 'null');
    return Number.isFinite(saved?.y) ? saved : null;
  } catch {
    return null;
  }
}

function watchPointer() {
  addEventListener('pointermove', (e) => {
    if (reduceMotion.matches || e.pointerType === 'touch') return;
    pointer = { x: e.clientX, y: e.clientY, active: true, moved: true };
    wake();
  }, { passive: true });
  addEventListener('click', (e) => {
    if (reduceMotion.matches) return;
    if (e.target.closest('a, button')) return;
    ripples = [...ripples.slice(-2), { x: e.clientX, y: e.clientY, t0: performance.now() }];
    wake();
  });
  const release = () => {
    pointer.active = false;
    wake();
  };
  document.documentElement.addEventListener('pointerleave', release);
  addEventListener('blur', release);
  addEventListener('scroll', () => {
    if (pointer.active) {
      pointer.active = false;
      wake();
    }
  }, { passive: true });
}

async function init() {
  await document.fonts.load(FONT);
  dpr = Math.min(window.devicePixelRatio || 1, 2);
  width = window.innerWidth;
  height = window.innerHeight;
  sizeCanvases(width, height);
  reel = fitsReel();
  root.classList.toggle('reel', reel);
  root.classList.toggle('snap', reel);
  pageW = root.clientWidth;
  history.scrollRestoration = 'manual';
  const saved = savedScroll();
  const target = sections.findIndex((p) => `#${p.id}` === location.hash);
  if (reel && saved?.reel) progress = saved.y;
  else if (reel && target >= 0) progress = target * pageW;
  arrange();
  if (!reel && saved && !saved.reel) scrollTo({ top: saved.y, behavior: 'instant' });
  const first = keyOf(sections[active]);
  if (!reduceMotion.matches) scatterFromRest();
  figure = undefined;
  setFigure(first, { instant: reduceMotion.matches, stagger: 900 });
  watchScroll();
  watchPointer();
  let pending = 0;
  addEventListener('resize', () => {
    cancelAnimationFrame(pending);
    pending = requestAnimationFrame(resize);
  });
}

init();
