import { constants, deflateSync } from 'node:zlib';
import { filterRow, ihdrOf, pngOf } from './pngcodec.js';
import { deflateOptimal } from './zopfli.js';

function wordsOf(rgba) {
  const aligned = rgba.byteOffset % 4 === 0 ? rgba : rgba.slice();
  return new Uint32Array(aligned.buffer, aligned.byteOffset, aligned.length >>> 2);
}

function analyse(rgba) {
  const n = rgba.length >>> 2;
  const u32 = wordsOf(rgba);
  let opaque = true;
  let grey = true;
  const counts = new Map();
  let tooMany = false;

  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!tooMany) {
      const w = u32[i];
      const c = counts.get(w);
      if (c === undefined) {
        if (counts.size === 256) tooMany = true;
        else counts.set(w, 1);
      } else {
        counts.set(w, c + 1);
      }
    }
  }

  let colours = null;
  if (!tooMany) {
    const tmp = new Uint8Array(4);
    const tmpU32 = new Uint32Array(tmp.buffer);
    colours = [];
    for (const [word, count] of counts.entries()) {
      tmpU32[0] = word;
      colours.push({ r: tmp[0], g: tmp[1], b: tmp[2], a: tmp[3], word, count });
    }
  }
  return { opaque, grey, colours };
}

function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  if (ct === 0) {
    for (let i = 0, d = 0; i < n; i++, d += 4) out[i] = rgba[d];
  } else if (ct === 4) {
    for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += 2) {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 3];
    }
  } else {
    for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += 3) {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 1];
      out[s + 2] = rgba[d + 2];
    }
  }
  return out;
}

function orderByAdjacency(colours, u32) {
  const k = colours.length;
  const wordToId = new Map();
  for (let i = 0; i < k; i++) wordToId.set(colours[i].word, i);

  // Sample horizontal pixel transitions to cluster frequently adjacent palette colors
  const adj = new Int32Array(k * k);
  let prev = wordToId.get(u32[0]);
  for (let i = 1; i < u32.length; i++) {
    const cur = wordToId.get(u32[i]);
    if (cur !== prev) {
      adj[prev * k + cur]++;
      adj[cur * k + prev]++;
      prev = cur;
    }
  }

  const transparent = [];
  const opaqueIds = [];
  for (let i = 0; i < k; i++) {
    if (colours[i].a !== 255) transparent.push(i);
    else opaqueIds.push(i);
  }
  transparent.sort((a, b) => colours[a].a - colours[b].a || colours[a].word - colours[b].word);

  const used = new Uint8Array(k);
  const ordered = transparent.map((id) => {
    used[id] = 1;
    return colours[id];
  });

  if (opaqueIds.length > 0) {
    opaqueIds.sort((a, b) => colours[b].count - colours[a].count || colours[a].word - colours[b].word);
    let cur = opaqueIds[0];
    used[cur] = 1;
    ordered.push(colours[cur]);

    for (let step = 1; step < opaqueIds.length; step++) {
      let bestId = -1;
      let bestScore = -1;
      const base = cur * k;
      for (let j = 0; j < opaqueIds.length; j++) {
        const cand = opaqueIds[j];
        if (used[cand]) continue;
        const sc = adj[base + cand];
        if (sc > bestScore || (sc === bestScore && colours[cand].word < colours[bestId].word)) {
          bestScore = sc;
          bestId = cand;
        }
      }
      cur = bestId;
      used[cur] = 1;
      ordered.push(colours[cur]);
    }
  }
  return ordered;
}

function buildPaletteForm(rgba, u32, colours, order) {
  let sorted;
  if (order === 'adjacency') {
    sorted = orderByAdjacency(colours, u32);
  } else {
    sorted = [...colours].sort((x, y) => {
      const ta = x.a === 255 ? 1 : 0;
      const tb = y.a === 255 ? 1 : 0;
      if (ta !== tb) return ta - tb;
      if (ta === 0 && x.a !== y.a) return x.a - y.a;
      if (order === 'luminance') {
        const lx = 299 * x.r + 587 * x.g + 114 * x.b;
        const ly = 299 * y.r + 587 * y.g + 114 * y.b;
        return lx - ly || x.word - y.word;
      }
      return y.count - x.count || x.word - y.word;
    });
  }

  const index = new Map();
  const plte = new Uint8Array(sorted.length * 3);
  let trnsLen = 0;
  for (let i = 0; i < sorted.length; i++) {
    const c = sorted[i];
    index.set(c.word, i);
    plte[i * 3] = c.r;
    plte[i * 3 + 1] = c.g;
    plte[i * 3 + 2] = c.b;
    if (c.a !== 255) trnsLen = i + 1;
  }
  const trns = trnsLen === 0 ? null : Uint8Array.from(sorted.slice(0, trnsLen), (c) => c.a);
  const n = rgba.length >>> 2;
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i]);
  return { colourType: 3, bpp: 1, samples: indices, plte, trns };
}

function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

function distinctPairs(row, seen, stamp) {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) {
      seen[pair] = stamp;
      n++;
    }
  }
  return n;
}

const ENTROPY_LUT = (() => {
  const lut = new Float64Array(4097);
  lut[0] = 0;
  for (let i = 1; i < lut.length; i++) lut[i] = i * Math.log2(i);
  return lut;
})();

function entropyCost(row, hist) {
  hist.fill(0);
  const n = row.length;
  for (let i = 0; i < n; i++) hist[row[i]]++;
  let sumNLogN = 0;
  for (let b = 0; b < 256; b++) {
    const c = hist[b];
    if (c > 0) sumNLogN += c < ENTROPY_LUT.length ? ENTROPY_LUT[c] : c * Math.log2(c);
  }
  return n * Math.log2(n) - sumNLogN;
}

function lzWeightedCost(row, hist, seen, stamp) {
  hist.fill(0);
  let pairs = 0;
  let nonZero = 0;
  let transitions = 0;
  let prev = row[0];
  hist[prev]++;
  if (prev !== 0) nonZero++;
  for (let i = 1; i < row.length; i++) {
    const cur = row[i];
    hist[cur]++;
    if (cur !== 0) nonZero++;
    if (cur !== prev) transitions++;
    const pair = (prev << 8) | cur;
    if (seen[pair] !== stamp) {
      seen[pair] = stamp;
      pairs++;
    }
    prev = cur;
  }
  return pairs * 6 + transitions + nonZero;
}

const BRUTE_CONTEXT = 16384;
const BRUTE_LEVEL = 1;

function applyFilter(samples, width, height, bpp, choice, out) {
  const stride = width * bpp;
  if (typeof choice === 'number') {
    for (let y = 0; y < height; y++) {
      const cur = samples.subarray(y * stride, (y + 1) * stride);
      const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
      const at = y * (stride + 1);
      out[at] = choice;
      filterRow(choice, cur, prev, bpp, out.subarray(at + 1, at + 1 + stride));
    }
    return out;
  }

  const trials = Array.from({ length: 5 }, (_, t) => {
    const r = new Uint8Array(stride + 1);
    r[0] = t;
    return r;
  });
  const seen = new Uint32Array(65536);
  const hist = new Uint16Array(256);
  let stamp = 0;

  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    const before = choice === 'brute' ? out.subarray(Math.max(0, at - BRUTE_CONTEXT), at) : null;
    let bestType = 0;
    let bestCost = Infinity;

    for (let t = 0; t < 5; t++) {
      const sub = trials[t].subarray(1);
      filterRow(t, cur, prev, bpp, sub);
      let cost;
      if (choice === 'minsum') cost = signedSum(sub);
      else if (choice === 'pairs') cost = distinctPairs(sub, seen, ++stamp);
      else if (choice === 'entropy') cost = entropyCost(sub, hist);
      else if (choice === 'lzw') cost = lzWeightedCost(sub, hist, seen, ++stamp);
      else {
        cost = deflateSync(
          trials[t],
          before.length === 0
            ? { level: BRUTE_LEVEL, memLevel: 9 }
            : { level: BRUTE_LEVEL, memLevel: 9, dictionary: before },
        ).length;
      }

      if (cost < bestCost) {
        bestCost = cost;
        bestType = t;
      }
    }
    out.set(trials[bestType], at);
  }
  return out;
}

const SCREEN_FAST = { level: 4, memLevel: 8, strategy: constants.Z_DEFAULT_STRATEGY };
const REFINE_PROFILES = [
  { level: 9, memLevel: 9, strategy: constants.Z_DEFAULT_STRATEGY },
  { level: 9, memLevel: 9, strategy: constants.Z_FILTERED },
];

export function squeezePng(rgba, width, height) {
  const { opaque, grey, colours } = analyse(rgba);
  const u32 = wordsOf(rgba);
  const forms = [];

  if (colours !== null) {
    forms.push({
      ...buildPaletteForm(rgba, u32, colours, 'count'),
      filters: [0, 'pairs'],
      allowBrute: false,
    });
    forms.push({
      ...buildPaletteForm(rgba, u32, colours, 'luminance'),
      filters: [0, 'minsum', 'pairs', 'lzw'],
      allowBrute: true,
    });
    forms.push({
      ...buildPaletteForm(rgba, u32, colours, 'adjacency'),
      filters: [0, 1, 'minsum', 'pairs'],
      allowBrute: false,
    });
  }

  if (colours === null || grey) {
    const key = opaque ? null : transparentKey(rgba, grey);
    let ct;
    let trns = null;
    if (grey) {
      ct = opaque || key !== null ? 0 : 4;
      if (key !== null) trns = Uint8Array.of(0, key);
    } else {
      ct = opaque || key !== null ? 2 : 6;
      if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
    }
    const bpp = ct === 0 ? 1 : ct === 2 ? 3 : ct === 4 ? 2 : 4;
    forms.push({
      colourType: ct,
      bpp,
      samples: samplesOf(rgba, ct),
      plte: null,
      trns,
      filters: [0, 1, 2, 4, 'minsum', 'pairs', 'entropy', 'lzw'],
      allowBrute: true,
    });
  }

  // Stage 1: Fast level-6 screen across all lossless (form, filter) candidates
  let bestHeuristic = null;
  let bestFormOnly = null;
  let bestFormBytes = Infinity;
  let scratch = null;

  for (let fi = 0; fi < forms.length; fi++) {
    const form = forms[fi];
    const rawLen = height * (width * form.bpp + 1);
    if (scratch === null || scratch.length !== rawLen) scratch = new Uint8Array(rawLen);
    const headerCost =
      (form.plte === null ? 0 : 12 + form.plte.length) +
      (form.trns === null ? 0 : 12 + form.trns.length);

    for (let j = 0; j < form.filters.length; j++) {
      const choice = form.filters[j];
      const raw = applyFilter(form.samples, width, height, form.bpp, choice, scratch);
      const z = deflateSync(raw, SCREEN_FAST);
      const total = z.length + headerCost;
      if (bestHeuristic === null || total < bestHeuristic.total) {
        bestHeuristic = { form, choice, raw: raw.slice(), z: new Uint8Array(z.buffer, z.byteOffset, z.length), headerCost, total };
      }
      if (form.allowBrute && total < bestFormBytes) {
        bestFormBytes = total;
        bestFormOnly = form;
      }
    }
  }

  // Stage 2: Run per-row brute-force filter search only on compact 1-2 bpp forms (stays well under 60s on 1-vCPU)
  const finalists = [bestHeuristic];
  if (bestFormOnly !== null && bestFormOnly.bpp <= 2) {
    const rawLen = height * (width * bestFormOnly.bpp + 1);
    const bruteRaw = applyFilter(bestFormOnly.samples, width, height, bestFormOnly.bpp, 'brute', new Uint8Array(rawLen));
    const headerCost =
      (bestFormOnly.plte === null ? 0 : 12 + bestFormOnly.plte.length) +
      (bestFormOnly.trns === null ? 0 : 12 + bestFormOnly.trns.length);
    const z = deflateSync(bruteRaw, SCREEN_FAST);
    finalists.push({
      form: bestFormOnly,
      choice: 'brute',
      raw: bruteRaw,
      z: new Uint8Array(z.buffer, z.byteOffset, z.length),
      headerCost,
      total: z.length + headerCost,
    });
  }

  // Stage 3: Pick strongest zlib stream among finalists, then run Zopfli optimal-parsing deflate
  let best = null;
  for (let i = 0; i < finalists.length; i++) {
    const f = finalists[i];
    if (best === null || f.total < best.total) best = f;
    for (let pi = 0; pi < REFINE_PROFILES.length; pi++) {
      const z9 = deflateSync(f.raw, REFINE_PROFILES[pi]);
      const t9 = z9.length + f.headerCost;
      if (t9 < best.total) {
        best = { ...f, z: new Uint8Array(z9.buffer, z9.byteOffset, z9.length), total: t9 };
      }
    }
  }

  // Run Zopfli on the winning candidate with tight deterministic work budget (<=11s local / <=35s on 1-vCPU container)
  const isCompact = best.raw.length <= 1_200_000;
  const zOpt = deflateOptimal(best.raw, {
    iterations: isCompact ? 2 : 1,
    chainLimit: isCompact ? 32 : 16,
    maxBlockSplitDepth: isCompact ? 3 : 2,
  });
  const tOpt = zOpt.length + best.headerCost;
  if (tOpt < best.total) {
    best = { ...best, z: zOpt, total: tOpt };
  }

  const chunks = [['IHDR', ihdrOf(width, height, best.form.colourType)]];
  if (best.form.plte !== null) chunks.push(['PLTE', best.form.plte]);
  if (best.form.trns !== null) chunks.push(['tRNS', best.form.trns]);
  chunks.push(['IDAT', best.z]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}
