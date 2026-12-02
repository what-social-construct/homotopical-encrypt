// In Paper 1's one-bit profile, the exact coordinate is zero throughout.
// The remaining information and parity coordinates share a Euclidean scale.
const readings = {
  public: {
    title: 'Two nearest points, one per lattice',
    text: 'The ciphertext (0, 2) has squared distance 2 to both (1, 1) and (−1, 1). Reflecting the picture across the vertical axis exchanges the points and fixes the ciphertext. Under independent uniform key and message signs, either message has probability ½.',
  },
  positive: {
    title: 'The rising lattice gives +1',
    text: 'For key +1, the unique closest point to (0, 2) is (1, 1). Its horizontal coordinate gives the message sign +1. The residual from that point to the ciphertext is (−1, 1), with squared length 2.',
  },
  negative: {
    title: 'The falling lattice gives −1',
    text: 'Keep the same ciphertext (0, 2) and use key −1. Its unique closest point is (−1, 1), so its message sign is −1. The residual is (1, 1), again with squared length 2.',
  },
  transport: {
    title: 'The transported message stays +1',
    text: 'In the +1 presentation, (0, 2) encodes +1 with opening +1. Carry that coefficient and opening into the −1 presentation. The ciphertext moves to (2, 0) and projects to (1, −1). Its horizontal coordinate still reads +1. Fresh-sign encryption of +1 under key −1 would use opening −1.',
  },
};

const styles = `
.one-bit { margin:0; font-family:var(--sans,sans-serif); }
.one-bit__layout { display:flex; flex-wrap:wrap; align-items:center; gap:1.25rem; }
.one-bit__board { flex:1 1 18rem; overflow:hidden; border-radius:7px; background:#142d2a; color:#eaf2ec; }
.one-bit__board svg { width:100%; max-height:320px; display:block; font:16px var(--sans,sans-serif); }
.one-bit__board text { fill:#eff7f1; paint-order:stroke; stroke:#142d2a; stroke-width:4px; stroke-linejoin:round; }
.one-bit__board .axis { fill:#b8ccc1; font:italic 18px var(--serif,serif); }
.one-bit__legend { display:flex; flex-wrap:wrap; align-items:center; justify-content:center; gap:.3rem 1rem; padding:.15rem .65rem .8rem; font-size:.88rem; }
.one-bit__legend span { display:inline-flex; align-items:center; gap:.4rem; }
.one-bit__legend i { display:inline-block; width:1.15em; border-top:2px solid #8cdac9; }
.one-bit__legend .falling { border-top:2px dashed #c7aff4; }
.one-bit__legend .cipher { border:0; width:.55em; height:.55em; background:#ffbe84; transform:rotate(45deg); }
.one-bit__panel { flex:1 1 15rem; min-width:0; }
.one-bit__panel label { display:block; font-weight:600; margin-bottom:.35rem; }
.one-bit__panel select { font:inherit; color:#193c33; max-width:100%; padding:.45rem .6rem; border:1px solid #95aa9c; border-radius:5px; background:#fffefa; }
.one-bit__panel select:focus-visible { outline:3px solid #d58132; outline-offset:3px; }
.one-bit__reading { margin-top:1.25rem; border-left:3px solid #31816a; padding-left:.8rem; }
.one-bit__reading strong { display:block; font:1.25rem/1.2 var(--serif,serif); }
.one-bit__reading p { margin:.35rem 0 0; line-height:1.48; }
.one-bit figcaption { margin:.75rem 0 0; color:#536a5d; font-size:.95rem; }
`;

// Plot-space coordinates are converted once, with the same unit on both axes.
const xPixel = x => 158 + 48 * x;
const yPixel = y => 147 - 48 * y;

function latticeLine(slope, color) {
  const samples = [-2, -1, 0, 1, 2].map(x =>
    `<circle cx="${xPixel(x)}" cy="${yPixel(slope * x)}" r="3" fill="${color}"/>`
  ).join('');
  const dash = slope < 0 ? 'stroke-dasharray="8 5"' : '';
  return `<g><line x1="${xPixel(-2.5)}" y1="${yPixel(-2.5 * slope)}"
    x2="${xPixel(2.5)}" y2="${yPixel(2.5 * slope)}" stroke="${color}" stroke-width="1.8" ${dash}/>${samples}</g>`;
}

function draw(figure, view) {
  const move = view === 'transport';
  const [bx, by] = move ? [2, 0] : [0, 2];
  const signs = view === 'public' ? [1, -1] : [view === 'positive' ? 1 : -1];
  const points = signs.map(slope => {
    // Projection onto (1, slope), whose squared length is 2.
    const x = (bx + slope * by) / 2;
    const y = slope * x;
    const px = xPixel(x), py = yPixel(y);
    const pair = `(${x}, ${y})`.replaceAll('-', '−');
    return `<line x1="${xPixel(bx)}" y1="${yPixel(by)}" x2="${px}" y2="${py}"
        stroke="#ffe1b5" stroke-width="1.8" stroke-dasharray="3 4"/>
      <circle cx="${px}" cy="${py}" r="5.5" fill="${slope > 0 ? '#8cdac9' : '#c7aff4'}" stroke="#142d2a" stroke-width="1.5"/>
      <text x="${px + 8 * x}" y="${py + 18}" text-anchor="${x > 0 ? 'start' : 'end'}">${pair}</text>`;
  }).join('');
  const destination = `<g transform="translate(${xPixel(bx)} ${yPixel(by)})">
    <path d="M0 -6 L6 0 L0 6 L-6 0 Z" fill="#ffbe84"/>
    <text x="0" y="-12" text-anchor="middle">(${bx}, ${by})</text></g>`;
  figure.querySelector('.one-bit__points').innerHTML = points + destination;
  const {title, text} = readings[view];
  figure.querySelector('svg').setAttribute('aria-label', title + '. ' + text);
  figure.querySelector('.one-bit__reading strong').textContent = title;
  figure.querySelector('.one-bit__reading p').textContent = text;
}

export function mountOneBit(host) {
  if (host.querySelector('.one-bit')) return;
  const figure = document.createElement('figure');
  figure.className = 'one-bit';
  figure.innerHTML = `
    <style>${styles}</style>
    <div class="one-bit__layout">
      <div class="one-bit__board">
        <svg viewBox="0 0 320 281" role="img">
          <path d="M38 51h240 M38 99h240 M38 195h240 M38 243h240 M62 27v240 M110 27v240 M206 27v240 M254 27v240" stroke="#354f46" fill="none"/>
          <path d="M25 147h269 M158 268V20" stroke="#849d90" fill="none"/>
          <text class="axis" x="299" y="151">x</text><text class="axis" x="166" y="21">y</text>
          ${latticeLine(1, '#8cdac9')}${latticeLine(-1, '#c7aff4')}
          <g class="one-bit__points"></g>
        </svg>
        <div class="one-bit__legend" aria-hidden="true">
          <span><i></i>Key +1</span><span><i class="falling"></i>Key −1</span><span><i class="cipher"></i>Ciphertext</span>
        </div>
      </div>
      <div class="one-bit__panel">
        <label>View<br>
          <select>
            <option value="public">Public ciphertext</option>
            <option value="positive">Given generating key +1</option>
            <option value="negative">Given generating key −1</option>
            <option value="transport">Transport from +1 to −1</option>
          </select>
        </label>
        <div class="one-bit__reading" role="status" aria-atomic="true"><strong></strong><p></p></div>
      </div>
    </div>
    <figcaption>The dots mark integer lattice points. The plot shows the information coordinate <i>x</i> and the parity coordinate <i>y</i>. The exact coordinate is zero throughout.</figcaption>`;
  host.appendChild(figure);
  const select = figure.querySelector('select');
  select.addEventListener('change', () => draw(figure, select.value));
  draw(figure, select.value);
}
