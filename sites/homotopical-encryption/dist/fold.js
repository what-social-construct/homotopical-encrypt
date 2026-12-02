// Paper 1, direct fresh-sign profile with n = 2, A = I, d = 1 and a = 0.
const signs = [[1, 1], [1, -1], [-1, 1], [-1, -1]];
const product = (a, b) => a.map((x, i) => x * b[i]);
const label = (v) => v.map(x => x > 0 ? '+' : '−').join('');
const number = (v) => String(v).replace('-', '−');
const ciphertext = (mask) => '(0, 0, 0, ' + mask.map(x => number(2 * x)).join(', ') + ')';
const indexOf = (v) => signs.findIndex(u => u.every((x, i) => x === v[i]));
const colors = ['#7ce4d0', '#f1bf70', '#b0b8fe', '#ffab9d'];
const stages = ['Choose signs', 'Group the pairs', 'Fix a ciphertext', 'Supply the basis'];
const pairs = signs.flatMap((key, k) => signs.map((message, s) => ({
  k, s, group: indexOf(product(key, message))
})));
const ease = value => {
  const t = Math.min(1, Math.max(0, value));
  return t * t * (3 - 2 * t);
};

const styles = `
.he-fold { color:#14332e; font-family:inherit; min-width:0 }
.he-fold, .he-fold * { box-sizing:border-box }
.he-fold [hidden] { display:none !important }
.he-fold .hf-board { background:#112a29; border-radius:8px; overflow:hidden }
.he-fold canvas { display:block; width:100%; height:clamp(246px,35vw,325px) }
.he-fold .hf-controls { display:flex; flex-wrap:wrap; align-items:center; gap:.55rem .75rem; margin:.85rem 0; }
.he-fold button,.he-fold select { font:inherit; font-size:.9rem; color:inherit; background:transparent; border:1px solid #95aba5; border-radius:5px; min-height:40px; padding:.32rem .7rem; cursor:pointer; line-height:1.2 }
.he-fold button:hover:not(:disabled),.he-fold select:hover { background:#e4eee9; border-color:#407c70 }
.he-fold button:focus-visible,.he-fold select:focus-visible,.he-fold input:focus-visible { outline:3px solid #007e78; outline-offset:2px }
.he-fold button:disabled { opacity:.42; cursor:default }
.he-fold button.hf-play { background:#173e37; color:white; border-color:#173e37; min-width:68px }
.he-fold button.hf-play:hover:not(:disabled) { background:#24584e }
.he-fold input[type=range] { min-width:70px; flex:1 1 100px; height:28px; accent-color:#007e78; margin:0; cursor:pointer }
.he-fold .hf-step { font-size:.86rem; font-variant-numeric:tabular-nums; white-space:nowrap }
.he-fold .hf-status { margin:.8rem 0 0; font-size:1rem; line-height:1.5 }
.he-fold .hf-status strong { display:block; font-weight:650; margin:0 0 .14rem }
.he-fold .hf-options { display:flex; flex-wrap:wrap; align-items:center; gap:.55rem 1rem; margin-top:.8rem }
.he-fold .hf-options label { display:flex; gap:.5rem; align-items:center; font-size:.91rem }
.he-fold .hf-options select { padding-right:.55rem; font-family:ui-monospace,monospace }
@media (max-width:430px) { .he-fold .hf-controls { gap:.45rem } .he-fold .hf-step { flex-basis:100% } .he-fold canvas { height:250px } }
`;

function attachStyle() {
  if (document.querySelector('style[data-he-fold]')) return;
  const style = document.createElement('style');
  style.dataset.heFold = '';
  style.textContent = styles;
  document.head.append(style);
}

function paint(canvas, time, mask, key) {
  const w = canvas.clientWidth, h = canvas.clientHeight;
  if (w < 1 || h < 1) return;
  const dpr = Math.min(window.devicePixelRatio || 1, 3);
  const pxW = Math.round(w * dpr), pxH = Math.round(h * dpr);
  if (canvas.width !== pxW || canvas.height !== pxH) {
    canvas.width = pxW; canvas.height = pxH;
  }
  const ctx = canvas.getContext('2d');
  if (!ctx) return;
  ctx.setTransform(pxW / w, 0, 0, pxH / h, 0, 0);
  ctx.fillStyle = '#112a29'; ctx.fillRect(0, 0, w, h);
  const compact = w < 420;
  const headerY = 24, startY = 66, endY = h - 27;
  const leftLabelX = compact ? 13 : Math.max(20, w * .045);
  const x0 = compact ? 53 : Math.max(78, w * .15);
  const x1 = w * (compact ? .49 : .46);
  const right = w * (compact ? .75 : .77);
  const col = i => x0 + (x1 - x0) * i / 3;
  const row = i => startY + (endY - startY) * i / 3;
  const merge = ease(time), isolate = ease(time - 1), select = ease(time - 2);
  const text = (value, x, y, color, size, align='left', mono=false) => {
    ctx.fillStyle = color;
    ctx.textAlign = align; ctx.textBaseline = 'middle';
    ctx.font = (mono ? '500 ' : '600 ') + size + 'px ' + (mono ? 'ui-monospace, monospace' : 'system-ui, sans-serif');
    ctx.fillText(value, x, y);
  };
  const dot = (x, y, r, color) => {
    ctx.beginPath(); ctx.arc(x, y, r, 0, 2 * Math.PI);
    ctx.fillStyle = color; ctx.fill();
  };
  function path(pair) {
    const x = col(pair.s), y = row(pair.k), ty = row(pair.group);
    ctx.beginPath(); ctx.moveTo(x, y);
    ctx.bezierCurveTo(x + (right - x) * .48, y, right - (right - x) * .36, ty, right, ty);
  }
  const family = (p) => p.group === mask;
  const selected = (p) => family(p) && p.k === key;
  // Paint the active paths last, preserving their visibility at crossings.
  const ordered = [...pairs].sort((a, b) =>
    Number(family(a)) + Number(selected(a)) - Number(family(b)) - Number(selected(b)));
  ordered.forEach(p => {
    const active = family(p), final = selected(p);
    const visibility = (active ? 1 : 1 - .94 * isolate) * (final ? 1 : 1 - .81 * select);
    ctx.save();
    ctx.globalAlpha = merge * visibility * (.28 + (active ? .55 * isolate : 0));
    ctx.strokeStyle = colors[p.group]; ctx.lineWidth = final ? 1.9 : 1.45;
    // Traveling dashes reveal the many-to-one map before the fibers settle.
    const extent = Math.max(1, right - col(p.s) + Math.abs(row(p.group) - row(p.k)));
    if (merge < 1) ctx.setLineDash([extent * merge, extent * 3]);
    path(p); ctx.stroke(); ctx.restore();
  });
  text('Key k', leftLabelX, headerY, '#d0e4df', compact ? 12 : 14);
  text('Message s', (x0+x1)/2, headerY, '#d0e4df', compact ? 12 : 14, 'center');
  text('Mask τ', right, headerY, '#d0e4df', compact ? 12 : 14);
  signs.forEach((v, i) => {
    text(label(v), col(i), startY - 24, '#b5d4cb', compact ? 13 : 15, 'center', true);
    text(label(v), leftLabelX, row(i), '#d0e4df', compact ? 14 : 16, 'left', true);
    ctx.save();
    ctx.globalAlpha = (.24 + .76 * merge) * (i === mask ? 1 : 1 - .74 * isolate);
    dot(right, row(i), 6, colors[i]);
    text(label(v), right + 14, row(i), colors[i], compact ? 15 : 17, 'left', true);
    ctx.restore();
  });
  ordered.forEach(p => {
    const active = family(p), final = selected(p);
    ctx.save();
    ctx.globalAlpha = (active ? 1 : 1 - .72 * isolate) * (final ? 1 : 1 - .55 * select);
    // A dark keyline makes pair markers readable on top of the paths.
    dot(col(p.s), row(p.k), 6.9, '#112a29');
    dot(col(p.s), row(p.k), 4.7, merge > .02 ? colors[p.group] : '#cadfd6');
    if (final && select > 0) {
      ctx.globalAlpha = select;
      ctx.strokeStyle = '#fff4ce'; ctx.lineWidth = 2;
      ctx.beginPath(); ctx.arc(col(p.s), row(p.k), 9, 0, Math.PI * 2); ctx.stroke();
    }
    ctx.restore();
  });
}

export function mountFold(container) {
  if (container.dataset.foldMounted) return;
  container.dataset.foldMounted = 'true';
  attachStyle();
  const root = document.createElement('div');
  root.className = 'he-fold';
  root.innerHTML = `
    <div class="hf-board"><canvas role="img" aria-label="Four rows of sign keys and four columns of messages map to four possible masks."></canvas></div>
    <div class="hf-controls" role="group" aria-label="Animation controls">
      <button class="hf-play" type="button">Play</button>
      <button class="hf-back" type="button">Back</button>
      <input class="hf-time" type="range" min="0" max="3" step="0.01" value="0" aria-label="Scrub through the construction">
      <button class="hf-next" type="button">Next</button>
      <button class="hf-reset" type="button">Reset</button>
      <span class="hf-step"></span>
    </div>
    <p class="hf-status" aria-live="polite" aria-atomic="true"><strong></strong><span></span></p>
    <div class="hf-options">
      <label class="hf-mask" hidden>Public mask <select aria-label="Choose a public mask"></select></label>
      <label class="hf-key" hidden>Generating key <select aria-label="Choose the generating key"></select></label>
    </div>`;
  container.append(root);
  const $ = q => root.querySelector(q);
  const canvas = $('canvas'), timeline = $('.hf-time'), play = $('.hf-play');
  const maskInput = $('.hf-mask select'), keyInput = $('.hf-key select');
  for (const input of [maskInput, keyInput]) {
    for (const [i, v] of signs.entries()) {
      const option = document.createElement('option');
      option.value = String(i); option.textContent = label(v); input.append(option);
    }
  }
  let mask = 1, key = 2, time = 0, running = false, last = 0, frame = 0;
  let stageShown = '';
  maskInput.value = String(mask); keyInput.value = String(key);
  const details = root.closest('details');
  const motion = window.matchMedia('(prefers-reduced-motion: reduce)');
  function accessibleText(stage) {
    const chosen = label(signs[mask]), chosenKey = label(signs[key]);
    const message = label(product(signs[key], signs[mask]));
    return [
      'Take two message bits and two fresh key bits, written as signs. Each dot is one of the 16 possible key–message pairs. This example uses A = I₂, scale d = 1 and exact coordinate a = 0.',
      'Multiply the signs coordinate by coordinate: τ = k ⊙ s. The 16 pairs group into four masks, with four pairs per mask.',
      'Mask ' + chosen + ' encodes the ciphertext ' + ciphertext(signs[mask]) + '. One pair in each key row produces it. For independent uniform keys and messages, each candidate message has probability ¼.',
      'For mask ' + chosen + ', the generating key ' + chosenKey + ' selects message ' + message + '. The supplied basis identifies its unique closest point. Recovery succeeds with probability 1, a fourfold gain over ¼.'
    ][stage];
  }
  function update() {
    const stage = Math.min(3, Math.floor(time + .0001));
    const signature = [stage, mask, key].join('/');
    if (signature !== stageShown) {
      stageShown = signature;
      $('.hf-status strong').textContent = stages[stage];
      $('.hf-status span').textContent = accessibleText(stage);
      $('.hf-step').textContent = (stage + 1) + ' of 4';
      $('.hf-mask').hidden = stage < 2; $('.hf-key').hidden = stage < 3;
    }
    timeline.value = String(time);
    timeline.setAttribute('aria-valuetext', 'Step ' + (stage + 1) + ' of 4. ' + stages[stage]);
    $('.hf-back').disabled = time <= 0;
    $('.hf-next').disabled = time >= 3;
    play.textContent = running ? 'Pause' : time >= 3 ? 'Replay' : 'Play';
    play.hidden = motion.matches;
    if (!details || details.open) paint(canvas, time, mask, key);
  }
  function stop() {
    running = false; cancelAnimationFrame(frame); last = 0; update();
  }
  function advance(now) {
    if (!running) return;
    if (last) time = Math.min(3, time + Math.min(now-last, 100) / 3100);
    last = now;
    if (time >= 3) { stop(); return; }
    update(); frame = requestAnimationFrame(advance);
  }
  const seek = v => { time = Math.max(0, Math.min(3, v)); stop(); };
  play.addEventListener('click', () => {
    if (running) { stop(); return; }
    if (time >= 3) time = 0;
    running = true; last = 0; update(); frame = requestAnimationFrame(advance);
  });
  $('.hf-back').addEventListener('click', () => seek(Math.ceil(time - .001) - 1));
  $('.hf-next').addEventListener('click', () => seek(Math.floor(time + .001) + 1));
  $('.hf-reset').addEventListener('click', () => {
    mask = 1; key = 2; maskInput.value = String(mask); keyInput.value = String(key); seek(0);
  });
  timeline.addEventListener('input', () => seek(Number(timeline.value)));
  maskInput.addEventListener('change', () => { mask = Number(maskInput.value); stop(); });
  keyInput.addEventListener('change', () => { key = Number(keyInput.value); stop(); });
  details?.addEventListener('toggle', () => details.open ? update() : stop());
  document.addEventListener('visibilitychange', () => { if (document.hidden && running) stop(); });
  motion.addEventListener('change', () => { if (motion.matches && running) stop(); else update(); });
  new ResizeObserver(update).observe(canvas);
  update();
}
