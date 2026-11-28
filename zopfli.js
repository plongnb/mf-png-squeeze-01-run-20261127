import { adler32 } from './pngcodec.js';

const WINDOW_SIZE = 32768;
const WINDOW_MASK = WINDOW_SIZE - 1;
const MAX_MATCH = 258;
const MIN_MATCH = 3;

const LEN_BASE = Uint16Array.of(
  3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31,
  35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258
);
const LEN_EXTRA = Uint8Array.of(
  0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2,
  3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0
);
const DIST_BASE = Uint16Array.of(
  1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193,
  257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577
);
const DIST_EXTRA = Uint8Array.of(
  0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6,
  7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13
);
const CL_ORDER = Uint8Array.of(16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15);
const CL_EXTRA = Uint8Array.of(0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 7);

const LEN_TO_SYM = new Uint16Array(259);
const LEN_TO_EX = new Uint8Array(259);
const LEN_TO_EXBITS = new Uint8Array(259);
for (let s = 0; s < 29; s++) {
  const base = LEN_BASE[s];
  const next = s === 28 ? 259 : LEN_BASE[s + 1];
  for (let l = base; l < next; l++) {
    LEN_TO_SYM[l] = 257 + s;
    LEN_TO_EX[l] = LEN_EXTRA[s];
    LEN_TO_EXBITS[l] = l - base;
  }
}

const DIST_TO_SYM = new Uint8Array(32769);
const DIST_TO_EX = new Uint8Array(32769);
const DIST_TO_EXVAL = new Uint16Array(32769);
for (let s = 0; s < 30; s++) {
  const base = DIST_BASE[s];
  const next = s === 29 ? 32769 : DIST_BASE[s + 1];
  for (let d = base; d < next; d++) {
    DIST_TO_SYM[d] = s;
    DIST_TO_EX[d] = DIST_EXTRA[s];
    DIST_TO_EXVAL[d] = d - base;
  }
}

const FIXED_LIT_LENS = new Uint8Array(288);
for (let i = 0; i <= 143; i++) FIXED_LIT_LENS[i] = 8;
for (let i = 144; i <= 255; i++) FIXED_LIT_LENS[i] = 9;
for (let i = 256; i <= 279; i++) FIXED_LIT_LENS[i] = 7;
for (let i = 280; i <= 287; i++) FIXED_LIT_LENS[i] = 8;
const FIXED_DIST_LENS = new Uint8Array(30).fill(5);

function reverseBits(code, len) {
  let r = 0;
  for (let i = 0; i < len; i++) {
    r = (r << 1) | (code & 1);
    code >>>= 1;
  }
  return r;
}

function canonicalCodes(lengths) {
  const n = lengths.length;
  const blCount = new Uint16Array(16);
  let maxLen = 0;
  for (let i = 0; i < n; i++) {
    const l = lengths[i];
    if (l > 0) {
      blCount[l]++;
      if (l > maxLen) maxLen = l;
    }
  }
  const nextCode = new Uint16Array(16);
  let code = 0;
  for (let bits = 1; bits <= maxLen; bits++) {
    code = (code + blCount[bits - 1]) << 1;
    nextCode[bits] = code;
  }
  const codes = new Uint16Array(n);
  for (let i = 0; i < n; i++) {
    const l = lengths[i];
    if (l !== 0) codes[i] = reverseBits(nextCode[l]++, l);
  }
  return codes;
}

const FIXED_LIT_CODES = canonicalCodes(FIXED_LIT_LENS);
const FIXED_DIST_CODES = canonicalCodes(FIXED_DIST_LENS);

// Optimal length-limited Huffman tree lengths via Package-Merge
function buildCodeLengths(freqs, maxBits) {
  const n = freqs.length;
  const lengths = new Uint8Array(n);
  const active = [];
  for (let i = 0; i < n; i++) {
    if (freqs[i] > 0) active.push({ sym: i, freq: freqs[i] });
  }
  if (active.length === 0) return lengths;
  if (active.length === 1) {
    lengths[active[0].sym] = 1;
    return lengths;
  }
  active.sort((a, b) => a.freq - b.freq || a.sym - b.sym);

  let prev = [];
  for (let b = 0; b < maxBits; b++) {
    const coins = new Array(active.length + (prev.length >>> 1));
    let k = 0;
    for (let i = 0; i < active.length; i++) {
      coins[k++] = { weight: active[i].freq, syms: [active[i].sym] };
    }
    for (let i = 0; i + 1 < prev.length; i += 2) {
      coins[k++] = {
        weight: prev[i].weight + prev[i + 1].weight,
        syms: prev[i].syms.concat(prev[i + 1].syms),
      };
    }
    coins.length = k;
    coins.sort((a, b) => a.weight - b.weight);
    prev = coins;
  }

  const take = 2 * active.length - 2;
  for (let i = 0; i < take; i++) {
    const syms = prev[i].syms;
    for (let j = 0; j < syms.length; j++) lengths[syms[j]]++;
  }
  return lengths;
}

function encodeCodeLengthsRLE(litLens, hlit, distLens, hdist) {
  const total = hlit + hdist;
  const all = new Uint8Array(total);
  for (let i = 0; i < hlit; i++) all[i] = litLens[i];
  for (let i = 0; i < hdist; i++) all[hlit + i] = distLens[i];

  const syms = [];
  const extras = [];
  let i = 0;
  while (i < total) {
    const val = all[i];
    let run = 1;
    while (i + run < total && all[i + run] === val) run++;
    i += run;
    if (val === 0) {
      while (run >= 11) {
        const take = Math.min(run, 138);
        syms.push(18);
        extras.push(take - 11);
        run -= take;
      }
      if (run >= 3) {
        syms.push(17);
        extras.push(run - 3);
        run = 0;
      }
      while (run > 0) {
        syms.push(0);
        extras.push(0);
        run--;
      }
    } else {
      syms.push(val);
      extras.push(0);
      run--;
      while (run >= 3) {
        const take = Math.min(run, 6);
        syms.push(16);
        extras.push(take - 3);
        run -= take;
      }
      while (run > 0) {
        syms.push(val);
        extras.push(0);
        run--;
      }
    }
  }
  return { syms, extras };
}

function computeDynamicHeaderAndBits(litFreqs, distFreqs) {
  litFreqs[256] = 1;
  const litLens = buildCodeLengths(litFreqs, 15);
  const distLens = buildCodeLengths(distFreqs, 15);

  let hlit = 286;
  while (hlit > 257 && litLens[hlit - 1] === 0) hlit--;
  let hdist = 30;
  while (hdist > 1 && distLens[hdist - 1] === 0) hdist--;

  const { syms, extras } = encodeCodeLengthsRLE(litLens, hlit, distLens, hdist);
  const clFreqs = new Uint32Array(19);
  for (let i = 0; i < syms.length; i++) clFreqs[syms[i]]++;
  const clLens = buildCodeLengths(clFreqs, 7);

  let hclen = 19;
  while (hclen > 4 && clLens[CL_ORDER[hclen - 1]] === 0) hclen--;

  let treeBits = 14 + hclen * 3;
  for (let i = 0; i < syms.length; i++) {
    const s = syms[i];
    treeBits += clLens[s] + CL_EXTRA[s];
  }

  let dataBits = 0;
  for (let i = 0; i < 286; i++) {
    if (litFreqs[i] > 0) dataBits += litFreqs[i] * litLens[i];
  }
  for (let i = 0; i < 29; i++) {
    const f = litFreqs[257 + i];
    if (f > 0) dataBits += f * LEN_EXTRA[i];
  }
  for (let i = 0; i < 30; i++) {
    const f = distFreqs[i];
    if (f > 0) dataBits += f * (distLens[i] + DIST_EXTRA[i]);
  }

  return {
    totalBits: 3 + treeBits + dataBits,
    litLens,
    distLens,
    hlit,
    hdist,
    hclen,
    clLens,
    rleSyms: syms,
    rleExtras: extras,
  };
}

function measureFixedBits(litFreqs, distFreqs) {
  let bits = 3 + FIXED_LIT_LENS[256];
  for (let i = 0; i < 286; i++) {
    if (i !== 256 && litFreqs[i] > 0) bits += litFreqs[i] * FIXED_LIT_LENS[i];
  }
  for (let i = 0; i < 29; i++) {
    const f = litFreqs[257 + i];
    if (f > 0) bits += f * LEN_EXTRA[i];
  }
  for (let i = 0; i < 30; i++) {
    const f = distFreqs[i];
    if (f > 0) bits += f * (5 + DIST_EXTRA[i]);
  }
  return bits;
}

class BitWriter {
  constructor(initialCap = 65536) {
    this.buf = new Uint8Array(initialCap);
    this.pos = 0;
    this.bitBuf = 0;
    this.bitLen = 0;
  }
  ensure(extra) {
    if (this.pos + extra <= this.buf.length) return;
    const next = new Uint8Array(Math.max(this.buf.length * 2, this.pos + extra));
    next.set(this.buf.subarray(0, this.pos));
    this.buf = next;
  }
  writeBits(val, count) {
    let bb = this.bitBuf | (val << this.bitLen);
    let bl = this.bitLen + count;
    if (bl >= 8) {
      this.ensure(4);
      while (bl >= 8) {
        this.buf[this.pos++] = bb & 0xff;
        bb >>>= 8;
        bl -= 8;
      }
    }
    this.bitBuf = bb;
    this.bitLen = bl;
  }
  alignByte() {
    if (this.bitLen > 0) {
      this.ensure(1);
      this.buf[this.pos++] = this.bitBuf & 0xff;
      this.bitBuf = 0;
      this.bitLen = 0;
    }
  }
  writeByte(b) {
    this.ensure(1);
    this.buf[this.pos++] = b;
  }
  writeU16LE(v) {
    this.ensure(2);
    this.buf[this.pos++] = v & 0xff;
    this.buf[this.pos++] = (v >>> 8) & 0xff;
  }
  writeU32BE(v) {
    this.ensure(4);
    this.buf[this.pos++] = (v >>> 24) & 0xff;
    this.buf[this.pos++] = (v >>> 16) & 0xff;
    this.buf[this.pos++] = (v >>> 8) & 0xff;
    this.buf[this.pos++] = v & 0xff;
  }
  writeBytes(src, start, end) {
    const len = end - start;
    this.ensure(len);
    this.buf.set(src.subarray(start, end), this.pos);
    this.pos += len;
  }
}

// Length-bucket boundary lengths (plus max) where bit costs step cleanly
const CHECK_LENS = Uint16Array.of(
  3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
  19, 22, 23, 26, 27, 30, 31, 34, 35, 42, 43, 50, 51, 58, 59,
  66, 67, 82, 83, 98, 99, 114, 115, 130, 131, 162, 163, 194, 195, 226, 227, 257, 258
);

// Extract Pareto-optimal (len, dist) match candidates for raw[start..end) using continuous 32KB history.
function collectWindowMatches(raw, start, end, head, prev, chainLimit) {
  const len = end - start;
  const mOff = new Int32Array(len + 1);
  const lens = [];
  const dists = [];
  const rawLen = raw.length;

  for (let i = 0; i < len; i++) {
    const pos = start + i;
    mOff[i] = lens.length;
    const maxAvail = Math.min(MAX_MATCH, end - pos);

    if (pos + 2 < rawLen) {
      const h = ((raw[pos] << 10) ^ (raw[pos + 1] << 5) ^ raw[pos + 2]) & 0x7fff;
      const headPrev = head[h];
      prev[pos & WINDOW_MASK] = headPrev;
      head[h] = pos;

      if (maxAvail >= MIN_MATCH) {
        let bestLen = MIN_MATCH - 1;

        // Fast RLE distance=1 check
        if (pos > 0 && raw[pos] === raw[pos - 1] && raw[pos + 1] === raw[pos] && raw[pos + 2] === raw[pos]) {
          let r = 3;
          const b = raw[pos];
          while (r < maxAvail && raw[pos + r] === b) r++;
          lens.push(r);
          dists.push(1);
          bestLen = r;
          if (bestLen >= maxAvail) continue;
        }

        let cur = headPrev;
        let chain = chainLimit;
        const minPos = Math.max(0, pos - WINDOW_SIZE);
        while (cur >= minPos && chain-- > 0) {
          const dist = pos - cur;
          if (raw[pos + bestLen] === raw[cur + bestLen] && raw[pos] === raw[cur] && raw[pos + 1] === raw[cur + 1]) {
            let m = 2;
            while (m < maxAvail && raw[pos + m] === raw[cur + m]) m++;
            if (m > bestLen) {
              bestLen = m;
              lens.push(m);
              dists.push(dist);
              if (bestLen >= maxAvail) break;
            }
          }
          cur = prev[cur & WINDOW_MASK];
        }
      }
    }
  }
  mOff[len] = lens.length;
  return {
    mOff,
    mLens: Uint16Array.from(lens),
    mDists: Uint16Array.from(dists),
  };
}

// Run shortest-path DP over raw[start..end) using collected Pareto matches and current bit-cost tables
function dpOptimalSlice(raw, start, end, mOff, mLens, mDists, litCost, distCost) {
  const n = end - start;
  const costs = new Float64Array(n + 1);
  costs.fill(1e30);
  costs[0] = 0;
  const bestL = new Uint16Array(n + 1);
  const bestD = new Uint16Array(n + 1);

  for (let i = 0; i < n; i++) {
    const c0 = costs[i];
    const b = raw[start + i];
    const cLit = c0 + litCost[b];
    if (cLit < costs[i + 1]) {
      costs[i + 1] = cLit;
      bestL[i + 1] = 1;
      bestD[i + 1] = 0;
    }

    const ms = mOff[i];
    const me = mOff[i + 1];
    if (ms === me) continue;

    const avail = n - i;
    let prevL = MIN_MATCH - 1;
    for (let k = ms; k < me; k++) {
      const rawMLen = mLens[k];
      const mLen = rawMLen > avail ? avail : rawMLen;
      if (mLen <= prevL) {
        if (rawMLen > avail) break;
        continue;
      }
      const dist = mDists[k];
      const dC = distCost[DIST_TO_SYM[dist]] + DIST_TO_EX[dist];

      // Evaluate short intermediate lengths and bucket boundaries sharing distance `dist`
      if (mLen <= 16) {
        for (let L = prevL + 1; L <= mLen; L++) {
          const sym = LEN_TO_SYM[L];
          const cM = c0 + litCost[sym] + LEN_TO_EX[L] + dC;
          if (cM < costs[i + L]) {
            costs[i + L] = cM;
            bestL[i + L] = L;
            bestD[i + L] = dist;
          }
        }
      } else {
        for (let ci = 0; ci < CHECK_LENS.length; ci++) {
          const L = CHECK_LENS[ci];
          if (L <= prevL) continue;
          if (L >= mLen) break;
          const sym = LEN_TO_SYM[L];
          const cM = c0 + litCost[sym] + LEN_TO_EX[L] + dC;
          if (cM < costs[i + L]) {
            costs[i + L] = cM;
            bestL[i + L] = L;
            bestD[i + L] = dist;
          }
        }
        const sym = LEN_TO_SYM[mLen];
        const cM = c0 + litCost[sym] + LEN_TO_EX[mLen] + dC;
        if (cM < costs[i + mLen]) {
          costs[i + mLen] = cM;
          bestL[i + mLen] = mLen;
          bestD[i + mLen] = dist;
        }
      }
      prevL = mLen;
      if (rawMLen > avail) break;
    }
  }

  // Reconstruct reversed then forward tokens
  const revL = [];
  const revD = [];
  let p = n;
  while (p > 0) {
    const L = bestL[p];
    const D = bestD[p];
    if (L <= 1) {
      revL.push(raw[start + p - 1]);
      revD.push(0);
      p--;
    } else {
      revL.push(L);
      revD.push(D);
      p -= L;
    }
  }
  revL.reverse();
  revD.reverse();
  return { lits: revL, dists: revD };
}

function freqsFromTokens(lits, dists, from, to) {
  const litFreqs = new Uint32Array(286);
  const distFreqs = new Uint32Array(30);
  for (let i = from; i < to; i++) {
    const d = dists[i];
    if (d === 0) {
      litFreqs[lits[i]]++;
    } else {
      litFreqs[LEN_TO_SYM[lits[i]]]++;
      distFreqs[DIST_TO_SYM[d]]++;
    }
  }
  return { litFreqs, distFreqs };
}

function evalRangeBits(lits, dists, from, to) {
  const { litFreqs, distFreqs } = freqsFromTokens(lits, dists, from, to);
  const dyn = computeDynamicHeaderAndBits(litFreqs, distFreqs).totalBits;
  const fix = measureFixedBits(litFreqs, distFreqs);
  return Math.min(dyn, fix);
}

// Recursively find dynamic block split indices on the token array
function findTokenSplits(lits, dists, from, to, maxDepth, splitsOut) {
  if (maxDepth <= 0 || to - from < 2048) return;
  const wholeBits = evalRangeBits(lits, dists, from, to);

  let bestSplit = -1;
  let bestGain = 160; // Require >20 bytes saving per block split

  // Coarse 8-way scan
  const steps = 8;
  const span = to - from;
  for (let s = 1; s < steps; s++) {
    const mid = from + Math.floor((span * s) / steps);
    const splitBits = evalRangeBits(lits, dists, from, mid) + evalRangeBits(lits, dists, mid, to);
    const gain = wholeBits - splitBits;
    if (gain > bestGain) {
      bestGain = gain;
      bestSplit = mid;
    }
  }
  if (bestSplit === -1) return;

  // Local refinement around bestSplit
  let step = Math.max(128, Math.floor(span / 32));
  while (step >= 128) {
    let improved = false;
    for (const cand of [bestSplit - step, bestSplit + step]) {
      if (cand > from + 512 && cand < to - 512) {
        const g = wholeBits - (evalRangeBits(lits, dists, from, cand) + evalRangeBits(lits, dists, cand, to));
        if (g > bestGain) {
          bestGain = g;
          bestSplit = cand;
          improved = true;
        }
      }
    }
    if (!improved) step >>>= 1;
  }

  findTokenSplits(lits, dists, from, bestSplit, maxDepth - 1, splitsOut);
  splitsOut.push(bestSplit);
  findTokenSplits(lits, dists, bestSplit, to, maxDepth - 1, splitsOut);
}

function buildCostTableFromBlock(lits, dists, from, to, litCostOut, distCostOut) {
  const { litFreqs, distFreqs } = freqsFromTokens(lits, dists, from, to);
  litFreqs[256] = 1;
  const litLens = buildCodeLengths(litFreqs, 15);
  const distLens = buildCodeLengths(distFreqs, 15);
  for (let i = 0; i < 286; i++) {
    litCostOut[i] = litLens[i] > 0 ? litLens[i] : 15.5;
  }
  for (let i = 0; i < 30; i++) {
    distCostOut[i] = distLens[i] > 0 ? distLens[i] : 15.5;
  }
}

function emitBlock(bw, raw, byteFrom, byteTo, lits, dists, tokFrom, tokTo, isFinal) {
  const { litFreqs, distFreqs } = freqsFromTokens(lits, dists, tokFrom, tokTo);
  const dyn = computeDynamicHeaderAndBits(litFreqs, distFreqs);
  const fixBits = measureFixedBits(litFreqs, distFreqs);
  const rawLen = byteTo - byteFrom;
  const storedBlocks = Math.max(1, Math.ceil(rawLen / 65535));
  const storedBits = storedBlocks * 40 + rawLen * 8 + 8; // conservative alignment bound

  if (storedBits <= dyn.totalBits && storedBits <= fixBits) {
    let at = byteFrom;
    for (let b = 0; b < storedBlocks; b++) {
      const len = Math.min(65535, byteTo - at);
      const lastStored = isFinal && b === storedBlocks - 1 ? 1 : 0;
      bw.writeBits(lastStored, 1);
      bw.writeBits(0, 2);
      bw.alignByte();
      bw.writeU16LE(len);
      bw.writeU16LE(~len & 0xffff);
      bw.writeBytes(raw, at, at + len);
      at += len;
    }
    return;
  }

  let litCodes;
  let litLens;
  let distCodes;
  let distLens;

  bw.writeBits(isFinal ? 1 : 0, 1);
  if (fixBits <= dyn.totalBits) {
    bw.writeBits(1, 2);
    litCodes = FIXED_LIT_CODES;
    litLens = FIXED_LIT_LENS;
    distCodes = FIXED_DIST_CODES;
    distLens = FIXED_DIST_LENS;
  } else {
    bw.writeBits(2, 2);
    bw.writeBits(dyn.hlit - 257, 5);
    bw.writeBits(dyn.hdist - 1, 5);
    bw.writeBits(dyn.hclen - 4, 4);
    for (let i = 0; i < dyn.hclen; i++) {
      bw.writeBits(dyn.clLens[CL_ORDER[i]], 3);
    }
    const clCodes = canonicalCodes(dyn.clLens);
    for (let i = 0; i < dyn.rleSyms.length; i++) {
      const s = dyn.rleSyms[i];
      bw.writeBits(clCodes[s], dyn.clLens[s]);
      if (s === 16) bw.writeBits(dyn.rleExtras[i], 2);
      else if (s === 17) bw.writeBits(dyn.rleExtras[i], 3);
      else if (s === 18) bw.writeBits(dyn.rleExtras[i], 7);
    }
    litLens = dyn.litLens;
    distLens = dyn.distLens;
    litCodes = canonicalCodes(litLens);
    distCodes = canonicalCodes(distLens);
  }

  for (let i = tokFrom; i < tokTo; i++) {
    const d = dists[i];
    if (d === 0) {
      const sym = lits[i];
      bw.writeBits(litCodes[sym], litLens[sym]);
    } else {
      const L = lits[i];
      const lSym = LEN_TO_SYM[L];
      bw.writeBits(litCodes[lSym], litLens[lSym]);
      const lEx = LEN_TO_EX[L];
      if (lEx > 0) bw.writeBits(LEN_TO_EXBITS[L], lEx);

      const dSym = DIST_TO_SYM[d];
      bw.writeBits(distCodes[dSym], distLens[dSym]);
      const dEx = DIST_TO_EX[d];
      if (dEx > 0) bw.writeBits(DIST_TO_EXVAL[d], dEx);
    }
  }
  bw.writeBits(litCodes[256], litLens[256]);
}

export function deflateOptimal(raw, { iterations = 4, chainLimit = 96, maxBlockSplitDepth = 4 } = {}) {
  const n = raw.length;
  const SLICE = 262144;
  const head = new Int32Array(32768).fill(-1);
  const prev = new Int32Array(WINDOW_SIZE);

  // Initial fixed Huffman costs
  const initLitCost = new Float64Array(286);
  for (let i = 0; i < 286; i++) initLitCost[i] = FIXED_LIT_LENS[i];
  const initDistCost = new Float64Array(30).fill(5);

  const bw = new BitWriter(Math.max(4096, n >>> 2));
  bw.writeByte(0x78);
  bw.writeByte(0xda);

  // Process independent 128KB DP slices (sharing 32KB lookback window), splitting dynamic blocks inside each
  for (let wStart = 0; wStart < n; wStart += SLICE) {
    const wEnd = Math.min(n, wStart + SLICE);
    const isLastSlice = wEnd === n;
    const { mOff, mLens, mDists } = collectWindowMatches(raw, wStart, wEnd, head, prev, chainLimit);

    let bestTok = dpOptimalSlice(raw, wStart, wEnd, mOff, mLens, mDists, initLitCost, initDistCost);
    const litCost = new Float64Array(286);
    const distCost = new Float64Array(30);

    for (let it = 1; it < iterations; it++) {
      buildCostTableFromBlock(bestTok.lits, bestTok.dists, 0, bestTok.lits.length, litCost, distCost);
      bestTok = dpOptimalSlice(raw, wStart, wEnd, mOff, mLens, mDists, litCost, distCost);
    }

    const splits = [0];
    findTokenSplits(bestTok.lits, bestTok.dists, 0, bestTok.lits.length, maxBlockSplitDepth, splits);
    splits.push(bestTok.lits.length);

    let byteAt = wStart;
    for (let bi = 0; bi < splits.length - 1; bi++) {
      const tFrom = splits[bi];
      const tTo = splits[bi + 1];
      let bLen = 0;
      for (let t = tFrom; t < tTo; t++) bLen += bestTok.dists[t] === 0 ? 1 : bestTok.lits[t];

      // One final single-block Zopfli refinement on split sub-block
      let blkLits = bestTok.lits;
      let blkDists = bestTok.dists;
      let emitFrom = tFrom;
      let emitTo = tTo;
      // Refine only moderate split blocks to stay well within 1-vCPU wall budget
      if (splits.length > 2 && bLen >= 4096 && bLen <= 65536) {
        buildCostTableFromBlock(blkLits, blkDists, tFrom, tTo, litCost, distCost);
        // Note: reuse mOff offsets shifted by byteAt - wStart via fast slice local DP
        const subOff = mOff.subarray(byteAt - wStart, byteAt - wStart + bLen + 1);
        const refined = dpOptimalSlice(raw, byteAt, byteAt + bLen, subOff, mLens, mDists, litCost, distCost);
        if (evalRangeBits(refined.lits, refined.dists, 0, refined.lits.length) < evalRangeBits(blkLits, blkDists, tFrom, tTo)) {
          blkLits = refined.lits;
          blkDists = refined.dists;
          emitFrom = 0;
          emitTo = refined.lits.length;
        }
      }

      const isFinal = isLastSlice && bi === splits.length - 2;
      emitBlock(bw, raw, byteAt, byteAt + bLen, blkLits, blkDists, emitFrom, emitTo, isFinal);
      byteAt += bLen;
    }
  }

  bw.alignByte();
  bw.writeU32BE(adler32(raw));
  return bw.buf.subarray(0, bw.pos);
}
