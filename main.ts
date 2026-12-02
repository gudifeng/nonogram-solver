import { mkdirSync, readFileSync, writeFileSync, existsSync, readdirSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return { width, height, rows: lines.slice(1, 1 + height).map(clue), cols: lines.slice(1 + height, 1 + height + width).map(clue) };
}

function lineClue(cells) {
  const out = [];
  let run = 0;
  for (const c of cells) {
    if (c === FILLED) run++;
    else if (run > 0) {
      out.push(run);
      run = 0;
    }
  }
  if (run > 0) out.push(run);
  return out;
}

function solveLine(line, clue, out, S) {
  const L = line.length;
  const k = clue.length;
  if (!S) {
    // fallback for standalone/test callers: allocate a fresh scratch
    S = {
      eb: new Int32Array(L + 1), fb: new Int32Array(L + 1),
      fwd: new Uint8Array((k + 1) * (L + 1)), bwd: new Uint8Array((k + 1) * (L + 2)),
      ce: new Uint8Array(L), fm: new Int32Array(L + 1),
    };
  }
  const emptyBefore = S.eb;
  const filledBefore = S.fb;
  for (let i = 0; i < L; i++) {
    emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
    filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => emptyBefore[b] - emptyBefore[a] === 0;
  const noFilled = (a, b) => filledBefore[b] - filledBefore[a] === 0;

  const W1 = L + 1;
  const fwd = S.fwd;
  for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
  // NB: fwd[j][0] (j>=1) is read but never written by the loop below; with a
  // reused scratch it would hold a STALE value. Zero it explicitly.
  for (let j = 1; j <= k; j++) fwd[j * W1] = 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let i = 1; i <= L; i++) {
      let ok = fwd[j * W1 + i - 1] === 1 && line[i - 1] !== FILLED;
      const s = i - len;
      if (!ok && s >= 0 && noEmpty(s, i)) {
        if (j === 1) ok = fwd[s] === 1;
        else ok = s >= 1 && line[s - 1] !== FILLED && fwd[(j - 1) * W1 + s - 1] === 1;
      }
      fwd[j * W1 + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W1 + L] !== 1) return false;

  const W2 = L + 2;
  const bwd = S.bwd;
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noFilled(i, L) ? 1 : 0;
  // NB: bwd[j][L] (j<k) is read but never written below; zero it explicitly
  // (stale values in a reused scratch would corrupt the result).
  for (let j = 0; j < k; j++) bwd[j * W2 + L] = 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== FILLED && bwd[j * W2 + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= L && noEmpty(i, e)) {
        if (j === k - 1) ok = bwd[k * W2 + e] === 1;
        else ok = e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
      }
      bwd[j * W2 + i] = ok ? 1 : 0;
    }
  }

  const canEmpty = S.ce;
  const fillMark = S.fm;
  canEmpty.fill(0, 0, L);
  fillMark.fill(0, 0, L + 1);
  for (let c = 0; c < L; c++) {
    if (line[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) {
        canEmpty[c] = 1;
        break;
      }
    }
  }
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noEmpty(s, s + len)) continue;
      const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      fillMark[s]++;
      fillMark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fillMark[c];
    const f = run > 0;
    const e = canEmpty[c] === 1;
    if (!f && !e) return false;
    out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
  }
  return true;
}

function lineSolve(puzzle, grid, budget = Infinity, dirtyRows = null, dirtyCols = null, S = null) {
  const { width: W, height: H, rows, cols } = puzzle;
  const rowDirty = dirtyRows ?? new Uint8Array(H).fill(1);
  const colDirty = dirtyCols ?? new Uint8Array(W).fill(1);
  const rowBuf = new Int8Array(W);
  const rowOut = new Int8Array(W);
  const colBuf = new Int8Array(H);
  const colOut = new Int8Array(H);
  let work = 0;

  for (let more = true; more; ) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        rowBuf[x] = grid[y * W + x];
        if (rowBuf[x] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++work > budget) return { status: 'stuck', work };
      if (!solveLine(rowBuf, rows[y], rowOut, S)) return { status: 'contradiction', work };
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) {
          grid[y * W + x] = rowOut[x];
          colDirty[x] = 1;
          more = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let unknown = 0;
      for (let y = 0; y < H; y++) {
        colBuf[y] = grid[y * W + x];
        if (colBuf[y] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++work > budget) return { status: 'stuck', work };
      if (!solveLine(colBuf, cols[x], colOut, S)) return { status: 'contradiction', work };
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) {
          grid[y * W + x] = colOut[y];
          rowDirty[y] = 1;
          more = true;
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return { status: 'stuck', work };
  return { status: verify(puzzle, grid) ? 'solved' : 'contradiction', work };
}

function verify(puzzle, grid) {
  const { width: W, height: H, rows, cols } = puzzle;
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) if (!same(lineClue(grid.subarray(y * W, (y + 1) * W)), rows[y])) return false;
  for (let x = 0; x < W; x++) if (!same(lineClue(Array.from({ length: H }, (_, y) => grid[y * W + x])), cols[x])) return false;
  return true;
}

function forEachPlacement(line, clue, emit) {
  const L = line.length;
  const k = clue.length;
  const starts = new Int32Array(k);
  const buf = new Int8Array(L);
  let stopped = false;
  function rec(pos, bi) {
    if (stopped) return;
    if (bi === k) {
      for (let i = pos; i < L; i++) if (line[i] === FILLED) return;
      buf.fill(EMPTY);
      for (let j = 0; j < k; j++) {
        const s = starts[j];
        for (let t = 0; t < clue[j]; t++) buf[s + t] = FILLED;
      }
      if (emit(buf) === false) stopped = true;
      return;
    }
    const len = clue[bi];
    for (let s = pos; s + len <= L; s++) {
      let ok = true;
      for (let j = pos; j < s; j++) if (line[j] === FILLED) { ok = false; break; }
      if (!ok) continue;
      for (let j = 0; j < len; j++) if (line[s + j] === EMPTY) { ok = false; break; }
      if (!ok) continue;
      if (s + len < L && line[s + len] === FILLED) continue;
      starts[bi] = s;
      rec(s + len + 1, bi + 1);
      if (stopped) return;
    }
  }
  rec(0, 0);
  return !stopped;
}

function countPlacements(line, clue, cap) {
  let n = 0;
  forEachPlacement(line, clue, () => { n++; return n <= cap; });
  return n;
}

// Total placement count for one line (capped at CAP), forward DP only.
// Cheaper than countLine (no backward pass, no per-cell counts); used to
// rank candidate branch lines (MRV).
function countTotal(line, clue, S) {
  const L = line.length, k = clue.length;
  const CAP = 1000000000;
  const eb = S.eb, fb = S.fb, fc = S.fc;
  for (let i = 0; i < L; i++) {
    eb[i + 1] = eb[i] + (line[i] === EMPTY ? 1 : 0);
    fb[i + 1] = fb[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => eb[b] - eb[a] === 0;
  const noFilled = (a, b) => fb[b] - fb[a] === 0;
  const W1 = L + 1;
  for (let i = 0; i <= L; i++) fc[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) fc[j * W1] = 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let i = 1; i <= L; i++) {
      let v = line[i - 1] !== FILLED ? fc[j * W1 + i - 1] : 0;
      const s = i - len;
      if (s >= 0 && noEmpty(s, i)) {
        let add = 0;
        if (j === 1) add = fc[s];
        else if (s >= 1 && line[s - 1] !== FILLED) add = fc[(j - 1) * W1 + s - 1];
        v += add;
        if (v > CAP) v = CAP;
      }
      fc[j * W1 + i] = v;
    }
  }
  return fc[k * W1 + L];
}

// Exact placement counts for one line (capped at CAP): total placements and,
// for each cell, how many placements have it FILLED. Same DP shape as
// solveLine, but counting instead of boolean reachability.
function countLine(line, clue, S) {
  const L = line.length, k = clue.length;
  const CAP = 1000000000;
  const eb = S.eb, fb = S.fb, fc = S.fc, bc = S.bc;
  for (let i = 0; i < L; i++) {
    eb[i + 1] = eb[i] + (line[i] === EMPTY ? 1 : 0);
    fb[i + 1] = fb[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => eb[b] - eb[a] === 0;
  const noFilled = (a, b) => fb[b] - fb[a] === 0;
  const W1 = L + 1, W2 = L + 2;
  for (let i = 0; i <= L; i++) fc[i] = noFilled(0, i) ? 1 : 0;
  // NB: fc[j][0] (j>=1) is read but never written below; with a reused
  // scratch it would hold a STALE value. Zero it explicitly.
  for (let j = 1; j <= k; j++) fc[j * W1] = 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let i = 1; i <= L; i++) {
      let v = line[i - 1] !== FILLED ? fc[j * W1 + i - 1] : 0;
      const s = i - len;
      if (s >= 0 && noEmpty(s, i)) {
        let add = 0;
        if (j === 1) add = fc[s];
        else if (s >= 1 && line[s - 1] !== FILLED) add = fc[(j - 1) * W1 + s - 1];
        v += add;
        if (v > CAP) v = CAP;
      }
      fc[j * W1 + i] = v;
    }
  }
  const total = fc[k * W1 + L];
  if (total === 0) return { total: 0, fill: null };
  for (let i = 0; i <= L; i++) bc[k * W2 + i] = noFilled(i, L) ? 1 : 0;
  // NB: bc[j][L] (j<k) is read but never written below; zero it explicitly.
  for (let j = 0; j < k; j++) bc[j * W2 + L] = 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    for (let i = L - 1; i >= 0; i--) {
      let v = line[i] !== FILLED ? bc[j * W2 + i + 1] : 0;
      const e = i + len;
      if (e <= L && noEmpty(i, e)) {
        let add = 0;
        if (j === k - 1) add = bc[k * W2 + e];
        else if (e < L && line[e] !== FILLED) add = bc[(j + 1) * W2 + e + 1];
        v += add;
        if (v > CAP) v = CAP;
      }
      bc[j * W2 + i] = v;
    }
  }
  const fill = new Int32Array(L);
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noEmpty(s, s + len)) continue;
      let left;
      if (j === 0) left = fc[s];
      else if (s >= 1 && line[s - 1] !== FILLED) left = fc[j * W1 + s - 1];
      else continue;
      if (left === 0) continue;
      const e = s + len;
      let right;
      if (j === k - 1) right = bc[k * W2 + e];
      else if (e < L && line[e] !== FILLED) right = bc[(j + 1) * W2 + e + 1];
      else continue;
      if (right === 0) continue;
      let ways = left * right;
      if (ways > CAP) ways = CAP;
      for (let c = s; c < e; c++) {
        const nv = fill[c] + ways;
        fill[c] = nv > CAP ? CAP : nv;
      }
    }
  }
  return { total, fill };
}

function solvePuzzle(puzzle, grid) {
  const { width: W, height: H, rows, cols } = puzzle;
  const lineBuf = new Int8Array(Math.max(W, H));
  // Shared DP scratch (solveLine + countLine). fc/bc hold placement counts.
  const maxL = Math.max(W, H);
  let maxK = 0;
  for (const c of rows) if (c.length > maxK) maxK = c.length;
  for (const c of cols) if (c.length > maxK) maxK = c.length;
  const S = {
    eb: new Int32Array(maxL + 1), fb: new Int32Array(maxL + 1),
    fwd: new Uint8Array((maxK + 1) * (maxL + 1)), bwd: new Uint8Array((maxK + 1) * (maxL + 2)),
    ce: new Uint8Array(maxL), fm: new Int32Array(maxL + 1),
    fc: new Int32Array((maxK + 1) * (maxL + 1)), bc: new Int32Array((maxK + 1) * (maxL + 2)),
  };
  let totalWork = 0;
  const WORK_BUDGET = 400000;

  function dfs(dirtyRows, dirtyCols) {
    const r = lineSolve(puzzle, grid, Infinity, dirtyRows, dirtyCols, S);
    totalWork += r.work;
    if (totalWork > WORK_BUDGET) return false;
    if (r.status === 'solved') return true;
    if (r.status === 'contradiction') return false;
    // Branch line (MRV): among the 6 lines with fewest UNKNOWN cells, pick
    // the one with the fewest PLACEMENTS (exact count). A line with few
    // unknowns can still have astronomically many placements; the count is
    // the true measure of how constrained it is.
    const cands = [];
    for (let y = 0; y < H; y++) {
      let u = 0;
      for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) u++;
      if (u === 0) continue;
      cands.push({ isRow: true, idx: y, unknown: u });
    }
    for (let x = 0; x < W; x++) {
      let u = 0;
      for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) u++;
      if (u === 0) continue;
      cands.push({ isRow: false, idx: x, unknown: u });
    }
    if (cands.length === 0) return verify(puzzle, grid);
    cands.sort((a, b) => a.unknown - b.unknown || (a.isRow === b.isRow ? a.idx - b.idx : a.isRow ? -1 : 1));
    const shortlist = cands.slice(0, 6);
    let best = null;
    for (const cand of shortlist) {
      const L2 = cand.isRow ? W : H;
      if (cand.isRow) for (let x = 0; x < W; x++) lineBuf[x] = grid[cand.idx * W + x];
      else for (let y = 0; y < H; y++) lineBuf[y] = grid[y * W + cand.idx];
      const ln = lineBuf.subarray(0, L2);
      const cl = cand.isRow ? rows[cand.idx] : cols[cand.idx];
      const tot = countTotal(ln, cl, S);
      if (tot === 0) return false;
      if (!best || tot < best.total || (tot === best.total && cand.unknown < best.unknown)) {
        best = { isRow: cand.isRow, idx: cand.idx, unknown: cand.unknown, total: tot };
      }
    }
    const L = best.isRow ? W : H;
    if (best.isRow) for (let x = 0; x < W; x++) lineBuf[x] = grid[best.idx * W + x];
    else for (let y = 0; y < H; y++) lineBuf[y] = grid[y * W + best.idx];
    // Copy: nested dfs() overwrites lineBuf; a view would corrupt the caller.
    const line = Int8Array.from(lineBuf.subarray(0, L));
    const clue = best.isRow ? rows[best.idx] : cols[best.idx];
    const { total, fill } = countLine(line, clue, S);
    if (total === 0) return false;
    const saved = grid.slice();

    function applyLinePlacement(placement) {
      const dR = new Uint8Array(H);
      const dC = new Uint8Array(W);
      if (best.isRow) {
        dR[best.idx] = 1;
        for (let x = 0; x < W; x++) {
          if (grid[best.idx * W + x] !== placement[x]) { grid[best.idx * W + x] = placement[x]; dC[x] = 1; }
        }
      } else {
        dC[best.idx] = 1;
        for (let y = 0; y < H; y++) {
          if (grid[y * W + best.idx] !== placement[y]) { grid[y * W + best.idx] = placement[y]; dR[y] = 1; }
        }
      }
      return [dR, dC];
    }

    if (total === 1) {
      // Line is forced: apply its single placement and continue.
      let thePlacement = null;
      forEachPlacement(line, clue, (p) => { thePlacement = Int8Array.from(p); return false; });
      const [dR, dC] = applyLinePlacement(thePlacement);
      const ok = dfs(dR, dC);
      if (!ok) grid.set(saved);
      return ok;
    }

    // Probe cell: the UNKNOWN cell whose exact FILLED/EMPTY split is most
    // balanced across all placements of this line. Try majority value first.
    let px = -1, bestScore = -1;
    for (let i = 0; i < L; i++) {
      if (line[i] !== UNKNOWN) continue;
      const f = fill[i];
      if (f === 0 || f === total) continue;
      const score = Math.min(f, total - f);
      if (score > bestScore) { bestScore = score; px = i; }
    }
    if (px === -1) {
      for (let i = 0; i < L; i++) if (line[i] === UNKNOWN) { px = i; break; }
      if (px === -1) return verify(puzzle, grid);
    }
    const cell = best.isRow ? best.idx * W + px : px * W + best.idx;
    const tryFilledFirst = fill[px] * 2 >= total;
    const first = tryFilledFirst ? FILLED : EMPTY;
    const second = tryFilledFirst ? EMPTY : FILLED;
    function cellDirty() {
      const dR = new Uint8Array(H), dC = new Uint8Array(W);
      if (best.isRow) { dR[best.idx] = 1; dC[px] = 1; } else { dR[px] = 1; dC[best.idx] = 1; }
      return [dR, dC];
    }
    grid[cell] = first;
    {
      const [dR, dC] = cellDirty();
      if (dfs(dR, dC)) return true;
    }
    grid.set(saved);
    grid[cell] = second;
    {
      const [dR, dC] = cellDirty();
      if (dfs(dR, dC)) return true;
    }
    grid.set(saved);
    return false;
  }

  return dfs(null, null);
}

if (!existsSync(O)) {
  mkdirSync(O, { recursive: true });
}

const ids = [];
for (const id of readdirSync(I).sort()) {
  if (id.startsWith('i') && id.match(/^i\d{3}$/)) {
    ids.push(id);
  }
}

for (const id of ids) {
  const puzzleText = readFileSync(join(I, id, 'puzzle.txt'), 'utf8');
  const puzzle = readPuzzle(puzzleText);
  
  const grid = new Int8Array(puzzle.width * puzzle.height);
  const budget = Infinity;
  const maxNodes = 1000000;
  
  solvePuzzle(puzzle, grid);
  
  if (!existsSync(join(O, id))) {
    mkdirSync(join(O, id), { recursive: true });
  }
  
  const solution = [];
  for (let y = 0; y < puzzle.height; y++) {
    const row = [];
    for (let x = 0; x < puzzle.width; x++) {
      row.push(grid[y * puzzle.width + x] === FILLED ? '#' : '.');
    }
    solution.push(row.join(''));
  }
  
  writeFileSync(join(O, id, 'solution.txt'), solution.join('\n') + '\n');
}