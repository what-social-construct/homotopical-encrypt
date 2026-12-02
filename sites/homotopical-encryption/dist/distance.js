// Paper 1, integer parity-target decision. In the displayed slice B = [2],
// the common leading zero coordinate of the target and lattice is omitted.
const coupling = 2;

function closestPoint(y) {
  // Completing the square gives 5(z - 2y/5)² + y²/5.
  const z = Math.round(coupling * y / (1 + coupling ** 2)) || 0;
  const parity = coupling * z;
  return { z, parity, distance: z ** 2 + (y - parity) ** 2 };
}

const styles = `
.sqdist { color:#172e2d; margin:0; font-family:inherit; }
.sqdist * { box-sizing:border-box; }
.sqdist__intro { margin:0 0 1.15rem; max-width:64ch; line-height:1.55; }
.sqdist__board { border:1px solid #29433f; border-radius:8px; background:#142d2a; overflow:hidden; }
.sqdist__board canvas { width:100%; height:clamp(285px,44vw,365px); display:block; }
.sqdist__legend { display:flex; flex-wrap:wrap; gap:.5rem 1.25rem; padding:.05rem 1.2rem .95rem; color:#dce8e0; font:500 .875rem/1.45 system-ui,sans-serif; }
.sqdist__legend span { display:inline-flex; align-items:center; gap:.45rem; }
.sqdist__legend i { width:.63rem; height:.63rem; flex-shrink:0; }
.sqdist__lattice { border:1.5px solid #e4f1df; border-radius:50%; }
.sqdist__target { background:#ffc29b; transform:rotate(45deg); }
.sqdist__disk { border:1.5px dashed #93dfbd; border-radius:50%; }
.sqdist__controls { display:flex; align-items:flex-end; flex-wrap:wrap; gap:1rem 2rem; margin:1.2rem 0 1rem; font:500 .95rem/1.4 system-ui,sans-serif; }
.sqdist__controls label { display:grid; gap:.38rem; }
.sqdist__controls select { width:6rem; font:inherit; color:inherit; border:1px solid #7e8e82; border-radius:5px; padding:.28rem .6rem; background:#fff; }
.sqdist__controls input { display:block; width:100%; min-height:1.65rem; margin:0; accent-color:#006d66; cursor:pointer; }
.sqdist__controls .sqdist__slider { flex:1 1 14rem; max-width:27rem; }
.sqdist__controls input:focus-visible,.sqdist__controls select:focus-visible { outline:3px solid #147b73; outline-offset:3px; }
.sqdist__outcome { border-left:3px solid #007b70; padding:.1rem 0 .12rem .85rem; }
.sqdist__outcome[data-accepted="false"] { border-color:#aa593f; }
.sqdist__outcome strong { display:block; font-size:1.05rem; }
.sqdist__outcome p { margin:.33rem 0 0; line-height:1.48; }
.sqdist__math { font-variant-numeric:tabular-nums; }
.sqdist__note { margin:.85rem 0 0; line-height:1.5; }
.sqdist__slider output { font-weight:650; font-variant-numeric:tabular-nums; }
`;

/** Draw using equal scales on the two axes so that the threshold is a disk. */
function drawPlot(canvas, y, threshold, nearest) {
  const rect = canvas.getBoundingClientRect();
  if (!rect.width || !rect.height) return;
  const ctx = canvas.getContext('2d');
  if (!ctx) return;
  const width = rect.width;
  const height = rect.height;
  const ratio = Math.min(window.devicePixelRatio || 1, 3);
  canvas.width = Math.round(width * ratio);
  canvas.height = Math.round(height * ratio);
  ctx.setTransform(canvas.width / width, 0, 0, canvas.height / height, 0, 0);

  const margin = { left: 36, right: 15, top: 27, bottom: 45 };
  const plotWidth = Math.max(1, width - margin.left - margin.right);
  const plotHeight = Math.max(1, height - margin.top - margin.bottom);
  const centerY = y / 2;
  // The framed slice holds the whole disk up to S = 9, the origin, and the
  // nearest point. Changing only S leaves both axes and all points fixed.
  const spanY = Math.max(8, Math.abs(y) + 6.8);
  const unit = Math.min(plotHeight / spanY, plotWidth / 7);
  const centerX = margin.left + plotWidth / 2;
  const midY = margin.top + plotHeight / 2;
  const px = x => centerX + x * unit;
  const py = v => midY - (v - centerY) * unit;
  const minX = -plotWidth / (2 * unit);
  const maxX = -minX;
  const minY = centerY - plotHeight / (2 * unit);
  const maxY = centerY + plotHeight / (2 * unit);

  function line(x1, y1, x2, y2, color, weight = 1, dash = []) {
    ctx.strokeStyle = color;
    ctx.lineWidth = weight;
    ctx.setLineDash(dash);
    ctx.beginPath();
    ctx.moveTo(px(x1), py(y1));
    ctx.lineTo(px(x2), py(y2));
    ctx.stroke();
    ctx.setLineDash([]);
  }
  function circle(x, v, radius, fill, stroke, weight = 1) {
    ctx.beginPath();
    ctx.arc(px(x), py(v), radius, 0, 2 * Math.PI);
    if (fill) { ctx.fillStyle = fill; ctx.fill(); }
    if (stroke) { ctx.strokeStyle = stroke; ctx.lineWidth = weight; ctx.stroke(); }
  }
  ctx.save();
  ctx.beginPath();
  ctx.rect(margin.left, margin.top, plotWidth, plotHeight);
  ctx.clip();
  for (let x = Math.ceil(minX); x <= maxX; x++) {
    line(x, minY, x, maxY, x === 0 ? '#779087' : '#304943', x === 0 ? 1.2 : .8);
  }
  for (let v = Math.ceil(minY); v <= maxY; v++) {
    line(minX, v, maxX, v, v === 0 ? '#779087' : '#304943', v === 0 ? 1.2 : .8);
  }
  if (threshold > 0) {
    ctx.setLineDash([5, 4]);
    circle(0, y, Math.sqrt(threshold) * unit, 'rgba(126,218,179,.12)', '#93dfbd', 1.6);
    ctx.setLineDash([]);
  }
  line(minX, coupling * minX, maxX, coupling * maxX, '#a9c5af', 1.2);
  line(0, y, nearest.z, y, '#f9c29a', 1.3, [3, 3]);
  line(nearest.z, y, nearest.z, nearest.parity, '#f9c29a', 1.3, [3, 3]);
  line(0, y, nearest.z, nearest.parity, '#ffc29b', 2.1);
  for (let z = Math.ceil(minX); z <= maxX; z++) {
    const parity = coupling * z;
    if (parity < minY || parity > maxY) continue;
    const inside = z ** 2 + (y - parity) ** 2 <= threshold;
    circle(z, parity, z === nearest.z ? 5.1 : 3.5,
      inside ? '#95e0ba' : '#19302b', inside ? '#b8eed0' : '#e0eadb', 1.5);
  }
  ctx.save();
  ctx.translate(px(0), py(y));
  ctx.rotate(Math.PI / 4);
  ctx.fillStyle = '#ffc29b';
  ctx.fillRect(-3.5, -3.5, 7, 7);
  ctx.restore();
  ctx.restore();

  ctx.font = '12px system-ui,sans-serif';
  ctx.fillStyle = '#b9cbbf';
  ctx.textAlign = 'center';
  const labelStep = unit < 22 ? 2 : 1;
  for (let x = Math.ceil(minX); x <= maxX; x++) {
    if (x % labelStep === 0) ctx.fillText(String(x), px(x), height - 26);
  }
  ctx.textAlign = 'right';
  for (let v = Math.ceil(minY); v <= maxY; v++) {
    if (v % labelStep === 0) ctx.fillText(String(v), margin.left - 7, py(v) + 4);
  }
  ctx.font = '500 13px system-ui,sans-serif';
  ctx.textAlign = 'left';
  ctx.fillStyle = '#dfebe1';
  ctx.fillText('Parity', margin.left, 16);
  ctx.textAlign = 'right';
  ctx.fillText('Information', width - margin.right, height - 7);
}

/** Install the parity-target plot in a persistent, possibly collapsed panel. */
export function mountDistance(container) {
  if (container.querySelector('.sqdist')) return;
  const figure = document.createElement('figure');
  figure.className = 'sqdist';
  figure.innerHTML = `
    <style>${styles}</style>
    <p class="sqdist__intro">Set the coupling to <i>B</i> = 2. The information and parity coordinates of each lattice point are (<i>z</i>, 2<i>z</i>) for an integer <i>z</i>. The target (0, <i>y</i>) lies on the vertical axis. Both have the same leading zero coordinate, which we omit here.</p>
    <div class="sqdist__board">
      <canvas role="img" aria-label="Squared-distance plot"></canvas>
      <div class="sqdist__legend" aria-hidden="true">
        <span><i class="sqdist__lattice"></i>Lattice points</span>
        <span><i class="sqdist__target"></i>Target</span>
        <span><i class="sqdist__disk"></i>Within threshold</span>
      </div>
    </div>
    <div class="sqdist__controls">
      <label>Parity target <span><i>y</i> =
        <select aria-label="Integer parity target y">
          <option value="-3">−3</option><option value="-2">−2</option><option value="-1">−1</option>
          <option>0</option><option>1</option><option>2</option><option selected>3</option><option>4</option>
        </select></span>
      </label>
      <label class="sqdist__slider"><span>Squared threshold <i>S</i> = <output>2</output></span>
        <input aria-label="Squared threshold S" type="range" min="0" max="9" value="2" step="1">
      </label>
    </div>
    <figcaption>
      <div class="sqdist__outcome" role="status" aria-live="polite" aria-atomic="true">
        <strong></strong><p class="sqdist__math"></p>
      </div>
      <p class="sqdist__note">In the general decision problem, the integer matrix <i>B</i>, the integer target <i>y</i> and the threshold <i>S</i> are all inputs. Paper 1 proves NP-completeness for that family.</p>
    </figcaption>`;
  container.appendChild(figure);
  const select = figure.querySelector('select');
  const slider = figure.querySelector('input');
  const output = figure.querySelector('output');
  const outcome = figure.querySelector('.sqdist__outcome');
  const verdict = outcome.querySelector('strong');
  const calculation = outcome.querySelector('p');
  const canvas = figure.querySelector('canvas');

  function update() {
    const y = Number(select.value);
    const threshold = Number(slider.value);
    const nearest = closestPoint(y);
    const accepted = nearest.distance <= threshold;
    output.value = String(threshold);
    outcome.dataset.accepted = String(accepted);
    verdict.textContent = accepted ? 'Yes · A lattice point meets the threshold.' : 'No · Every lattice point is outside the threshold.';
    const z = nearest.z < 0 ? `(${nearest.z})` : String(nearest.z);
    const parity = nearest.parity < 0 ? `(${nearest.parity})` : String(nearest.parity);
    calculation.textContent = `Closest point (${nearest.z}, ${nearest.parity}). Squared distance = ${z}² + (${y} − ${parity})² = ${nearest.distance} ${accepted ? '≤' : '>'} ${threshold}.`;
    canvas.setAttribute('aria-label', `Parity target (0, ${y}) and graph lattice (z, 2z). The closest point is (${nearest.z}, ${nearest.parity}) at squared distance ${nearest.distance}. The threshold is ${threshold}.`);
    drawPlot(canvas, y, threshold, nearest);
  }
  select.addEventListener('change', update);
  slider.addEventListener('input', update);
  const redraw = () => {
    const y = Number(select.value);
    drawPlot(canvas, y, Number(slider.value), closestPoint(y));
  };
  if (typeof ResizeObserver === 'function') new ResizeObserver(redraw).observe(canvas);
  else window.addEventListener('resize', redraw);
  update();
}
