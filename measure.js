/* 香榧叶片测量 —— 核心算法（无外部依赖，浏览器内离线运行）v2
 * 流程：找四角定位方块（自动认新旧底板）→ 透视拉正 → 叶片/纸张分割
 *       → 相连的叶片/枝条按骨架拆开、去掉枝干 → 每片叶子沿中脉（骨架曲线）测量
 * 坐标约定：
 *   原图坐标：像素 i 覆盖 [i, i+1)，中心在 i+0.5
 *   底板坐标：毫米（mm），与打印底板 1:1（名义尺寸，打印缩放用 sx/sy 校正）
 *   拉正图坐标：像素中心在整数处，mm = region.x0 + (px + 0.5) / S
 */
(function (root) {
  'use strict';

  const BOARDS = {
    v1: {
      id: 'v1', name: '旧版底板（30 格）',
      markers: [[20, 35], [190, 35], [190, 215], [20, 215]], // 左上 右上 右下 左下（中心，mm）
      holes: [1, 0, 0, 0],                                 // 左上带 4×4 白心
      markerArea: [128, 144, 144, 144],
      region: { x0: 27, y0: 44, x1: 183, y1: 172 },
      grid: { x0: 30, y0: 45, cw: 50, rh: 12, cols: 3, rows: 10 },
      num: { dx0: 0.5, dx1: 5.4, dy0: 4.0, dy1: 7.9 },     // 每格编号数字所在的小框（相对格子左上角）
    },
    v2: {
      id: 'v2', name: '新版底板（自由摆放）',
      markers: [[16, 18], [194, 18], [194, 262], [16, 262]],
      holes: [1, 1, 0, 0],                                 // 上面两个带白心
      markerArea: [128, 128, 144, 144],
      region: { x0: 24, y0: 26, x1: 186, y1: 254 },
    },
  };
  const BOARD = BOARDS.v1;

  /* ---------- 线性代数 ---------- */
  function solveLinear(A, b) {
    const n = b.length;
    const M = A.map((row, i) => row.slice().concat([b[i]]));
    for (let c = 0; c < n; c++) {
      let p = c;
      for (let r = c + 1; r < n; r++) if (Math.abs(M[r][c]) > Math.abs(M[p][c])) p = r;
      if (Math.abs(M[p][c]) < 1e-12) throw new Error('矩阵奇异');
      const t = M[c]; M[c] = M[p]; M[p] = t;
      for (let r = c + 1; r < n; r++) {
        const f = M[r][c] / M[c][c];
        if (f) for (let k = c; k <= n; k++) M[r][k] -= f * M[c][k];
      }
    }
    const x = new Array(n);
    for (let r = n - 1; r >= 0; r--) {
      let s = M[r][n];
      for (let k = r + 1; k < n; k++) s -= M[r][k] * x[k];
      x[r] = s / M[r][r];
    }
    return x;
  }

  // 求 src(底板 mm) → dst(图像 px) 的单应矩阵
  function homography(src, dst) {
    const A = [], b = [];
    for (let k = 0; k < 4; k++) {
      const [x, y] = src[k], [X, Y] = dst[k];
      A.push([x, y, 1, 0, 0, 0, -x * X, -y * X]); b.push(X);
      A.push([0, 0, 0, x, y, 1, -x * Y, -y * Y]); b.push(Y);
    }
    const h = solveLinear(A, b);
    return [h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7], 1];
  }
  function applyH(H, x, y) {
    const w = H[6] * x + H[7] * y + H[8];
    return [(H[0] * x + H[1] * y + H[2]) / w, (H[3] * x + H[4] * y + H[5]) / w];
  }

  // 多项式最小二乘 v = p(u)
  function fitPoly(us, vs, deg) {
    const n = us.length;
    let um = 0; for (let i = 0; i < n; i++) um += us[i]; um /= n;
    let sc = 1e-9; for (let i = 0; i < n; i++) sc = Math.max(sc, Math.abs(us[i] - um));
    const m = deg + 1;
    const A = [], b = new Array(m).fill(0);
    for (let r = 0; r < m; r++) A.push(new Array(m).fill(0));
    const pw = new Array(2 * m);
    for (let i = 0; i < n; i++) {
      const t = (us[i] - um) / sc;
      pw[0] = 1; for (let k = 1; k < 2 * m; k++) pw[k] = pw[k - 1] * t;
      for (let r = 0; r < m; r++) { b[r] += pw[r] * vs[i]; for (let c = 0; c < m; c++) A[r][c] += pw[r + c]; }
    }
    for (let r = 0; r < m; r++) A[r][r] += 1e-9;
    const co = solveLinear(A, b);
    return {
      f(u) { const t = (u - um) / sc; let s = 0, p = 1; for (let k = 0; k < m; k++) { s += co[k] * p; p *= t; } return s; },
      d(u) { const t = (u - um) / sc; let s = 0, p = 1; for (let k = 1; k < m; k++) { s += k * co[k] * p; p *= t; } return s / sc; },
    };
  }

  function quantile(arr, q) {
    if (!arr.length) return 0;
    const a = Float32Array.from(arr); a.sort();
    return a[Math.min(a.length - 1, Math.max(0, Math.floor(q * (a.length - 1))))];
  }

  /* ---------- 图像采样 ---------- */
  // 原图双线性采样（输入原图连续坐标），结果写入 out[0..2]
  function sampleRGB(img, X, Y, out) {
    const W = img.width, Hh = img.height, d = img.data;
    let x = X - 0.5, y = Y - 0.5;
    if (x < 0) x = 0; else if (x > W - 1.001) x = W - 1.001;
    if (y < 0) y = 0; else if (y > Hh - 1.001) y = Hh - 1.001;
    const i0 = x | 0, j0 = y | 0, fx = x - i0, fy = y - j0;
    const p00 = (j0 * W + i0) * 4, p10 = p00 + 4, p01 = p00 + W * 4, p11 = p01 + 4;
    const w00 = (1 - fx) * (1 - fy), w10 = fx * (1 - fy), w01 = (1 - fx) * fy, w11 = fx * fy;
    out[0] = d[p00] * w00 + d[p10] * w10 + d[p01] * w01 + d[p11] * w11;
    out[1] = d[p00 + 1] * w00 + d[p10 + 1] * w10 + d[p01 + 1] * w01 + d[p11 + 1] * w11;
    out[2] = d[p00 + 2] * w00 + d[p10 + 2] * w10 + d[p01 + 2] * w01 + d[p11 + 2] * w11;
  }

  /* ---------- 连通域 ---------- */
  function labelComponents(mask, w, h, conn8, labels) {
    labels = labels || new Int32Array(w * h);
    const stack = new Int32Array(w * h);
    const comps = [null];
    let id = 0;
    const N = w * h;
    for (let p0 = 0; p0 < N; p0++) {
      if (!mask[p0] || labels[p0]) continue;
      id++;
      let sp = 0; stack[sp++] = p0; labels[p0] = id;
      let area = 0, sx = 0, sy = 0, minx = w, maxx = -1, miny = h, maxy = -1;
      while (sp) {
        const p = stack[--sp];
        const y = (p / w) | 0, x = p - y * w;
        area++; sx += x; sy += y;
        if (x < minx) minx = x; if (x > maxx) maxx = x; if (y < miny) miny = y; if (y > maxy) maxy = y;
        for (let dy = -1; dy <= 1; dy++) {
          const yy = y + dy; if (yy < 0 || yy >= h) continue;
          for (let dx = -1; dx <= 1; dx++) {
            if (!dx && !dy) continue;
            if (!conn8 && dx && dy) continue;
            const xx = x + dx; if (xx < 0 || xx >= w) continue;
            const q = yy * w + xx;
            if (mask[q] && !labels[q]) { labels[q] = id; stack[sp++] = q; }
          }
        }
      }
      comps.push({ id, area, cx: sx / area, cy: sy / area, minx, maxx, miny, maxy });
    }
    return { labels, comps };
  }

  /* ---------- 形态学工具：距离变换、细化（骨架）、骨架图 ---------- */
  // 倒角距离变换（3-4），返回到最近背景像素的距离（像素），图外算背景
  function chamferDT(m, w, h) {
    const d = new Float32Array(w * h), INF = 1e9;
    for (let i = 0; i < w * h; i++) d[i] = m[i] ? INF : 0;
    for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) {
      const p = y * w + x; if (!d[p]) continue;
      let v = d[p];
      const a = x > 0 ? d[p - 1] + 3 : 3, b = y > 0 ? d[p - w] + 3 : 3;
      const c = x > 0 && y > 0 ? d[p - w - 1] + 4 : 4, e = x < w - 1 && y > 0 ? d[p - w + 1] + 4 : 4;
      if (a < v) v = a; if (b < v) v = b; if (c < v) v = c; if (e < v) v = e;
      d[p] = v;
    }
    for (let y = h - 1; y >= 0; y--) for (let x = w - 1; x >= 0; x--) {
      const p = y * w + x; if (!d[p]) continue;
      let v = d[p];
      const a = x < w - 1 ? d[p + 1] + 3 : 3, b = y < h - 1 ? d[p + w] + 3 : 3;
      const c = x < w - 1 && y < h - 1 ? d[p + w + 1] + 4 : 4, e = x > 0 && y < h - 1 ? d[p + w - 1] + 4 : 4;
      if (a < v) v = a; if (b < v) v = b; if (c < v) v = c; if (e < v) v = e;
      d[p] = v;
    }
    for (let i = 0; i < w * h; i++) d[i] /= 3;
    return d;
  }

  // Zhang-Suen 细化（原地修改；要求四周留 1 像素空白）
  function thin(m, w, h) {
    let list = [];
    for (let p = 0; p < w * h; p++) if (m[p]) list.push(p);
    const del = [];
    let changed = true;
    while (changed) {
      changed = false;
      for (let sub = 0; sub < 2; sub++) {
        del.length = 0;
        for (let i = 0; i < list.length; i++) {
          const p = list[i];
          if (!m[p]) continue;
          const P2 = m[p - w], P3 = m[p - w + 1], P4 = m[p + 1], P5 = m[p + w + 1], P6 = m[p + w], P7 = m[p + w - 1], P8 = m[p - 1], P9 = m[p - w - 1];
          const B = P2 + P3 + P4 + P5 + P6 + P7 + P8 + P9;
          if (B < 2 || B > 6) continue;
          const A = (!P2 && P3) + (!P3 && P4) + (!P4 && P5) + (!P5 && P6) + (!P6 && P7) + (!P7 && P8) + (!P8 && P9) + (!P9 && P2);
          if (A !== 1) continue;
          if (sub === 0) { if (P2 && P4 && P6) continue; if (P4 && P6 && P8) continue; }
          else { if (P2 && P4 && P8) continue; if (P2 && P6 && P8) continue; }
          del.push(p);
        }
        for (let i = 0; i < del.length; i++) m[del[i]] = 0;
        if (del.length) changed = true;
      }
      list = list.filter(p => m[p]);
    }
    // 去掉多余像素：邻居 ≥2 个且邻居彼此连成一团（删掉不影响连通、也不是端点）
    const DX = [0, 1, 1, 1, 0, -1, -1, -1], DY = [-1, -1, 0, 1, 1, 1, 0, -1];
    const OFF8 = DX.map((dx, k) => DY[k] * w + dx);
    const ADJ = DX.map((_, i) => DX.map((__, j) => i !== j && Math.max(Math.abs(DX[i] - DX[j]), Math.abs(DY[i] - DY[j])) === 1));
    const groups = (p) => {
      const on = OFF8.map(o => m[p + o]);
      const seen = [0, 0, 0, 0, 0, 0, 0, 0];
      let g = 0, cnt = 0;
      for (let i = 0; i < 8; i++) {
        if (!on[i]) continue; cnt++;
        if (seen[i]) continue; g++;
        const st = [i]; seen[i] = 1;
        while (st.length) { const a = st.pop(); for (let j = 0; j < 8; j++) if (on[j] && !seen[j] && ADJ[a][j]) { seen[j] = 1; st.push(j); } }
      }
      return [g, cnt];
    };
    for (let pass = 0; pass < 3; pass++) {
      let ch = 0;
      for (let i = 0; i < list.length; i++) {
        const p = list[i]; if (!m[p]) continue;
        const [g, cnt] = groups(p);
        if (g === 1 && cnt >= 2 && cnt <= 4) {
          // 两个邻居且相邻（线端的 L 形）时保留，避免把线端一点点吃掉
          if (cnt === 2) {
            let a = -1, b = -1; for (let k = 0; k < 8; k++) if (m[p + OFF8[k]]) { if (a < 0) a = k; else b = k; }
            if (!(a % 2 === 0 && b % 2 === 0)) continue; // 只删正交拐角
          }
          m[p] = 0; ch++;
        }
      }
      if (!ch) break;
    }
    return m;
  }

  // 骨架 → 图（节点 = 端点/分叉团，边 = 节点间的像素链）
  function buildGraph(sk, w, h) {
    const OFF = [-w - 1, -w, -w + 1, -1, 1, w - 1, w, w + 1];
    const deg = new Uint8Array(w * h);
    const pix = [];
    for (let p = 0; p < w * h; p++) if (sk[p]) {
      let c = 0; for (let k = 0; k < 8; k++) if (sk[p + OFF[k]]) c++;
      deg[p] = c; pix.push(p);
    }
    const nodeOf = new Int32Array(w * h).fill(-1);
    const nodes = [];
    for (const p of pix) {
      if (deg[p] === 2 || nodeOf[p] >= 0) continue;
      const id = nodes.length, members = [p];
      nodeOf[p] = id;
      if (deg[p] >= 3) {
        for (let i = 0; i < members.length; i++) {
          const a = members[i];
          for (let k = 0; k < 8; k++) { const b = a + OFF[k]; if (sk[b] && deg[b] >= 3 && nodeOf[b] < 0) { nodeOf[b] = id; members.push(b); } }
        }
      }
      let sx = 0, sy = 0; for (const a of members) { sx += a % w; sy += (a / w) | 0; }
      sx /= members.length; sy /= members.length;
      let rep = members[0], bd = Infinity;
      for (const a of members) { const d = (a % w - sx) ** 2 + (((a / w) | 0) - sy) ** 2; if (d < bd) { bd = d; rep = a; } }
      nodes.push({ id, members, rep, x: sx, y: sy, edges: [] });
    }
    const used = new Uint8Array(w * h);
    const edges = [];
    const stepLen = (a, b) => (Math.abs(a - b) === 1 || Math.abs(a - b) === w) ? 1 : Math.SQRT2;
    const seenPair = new Set();
    for (const nd of nodes) {
      for (const a of nd.members) {
        for (let k = 0; k < 8; k++) {
          const q = a + OFF[k];
          if (!sk[q]) continue;
          if (nodeOf[q] >= 0) {           // 两个不同节点直接相邻
            const o = nodeOf[q]; if (o === nd.id) continue;
            const key = Math.min(o, nd.id) + ',' + Math.max(o, nd.id);
            if (seenPair.has(key)) continue; seenPair.add(key);
            const e = { id: edges.length, a: nd.id, b: o, px: [], len: stepLen(a, q) };
            edges.push(e); nd.edges.push(e.id); nodes[o].edges.push(e.id);
            continue;
          }
          if (used[q]) continue;
          const px = [q]; used[q] = 1;
          let prev = a, cur = q, end = -1, len = stepLen(a, q), endPix = -1;
          for (let guard = 0; guard < w * h; guard++) {
            let nxt = -1, nodeHit = -1;
            for (let kk = 0; kk < 8; kk++) {
              const r = cur + OFF[kk];
              if (!sk[r] || r === prev) continue;
              if (nodeOf[r] >= 0) { if (!(nodeOf[r] === nd.id && px.length === 1 && r === a)) { if (nodeHit < 0 || (Math.abs(r - cur) === 1 || Math.abs(r - cur) === w)) nodeHit = r; } }
              else if (!used[r]) { if (nxt < 0 || (Math.abs(r - cur) === 1 || Math.abs(r - cur) === w)) nxt = r; }
            }
            if (nodeHit >= 0 && !(nodeOf[nodeHit] === nd.id && px.length < 3)) { end = nodeOf[nodeHit]; endPix = nodeHit; len += stepLen(cur, nodeHit); break; }
            if (nxt < 0) { if (nodeHit >= 0) { end = nodeOf[nodeHit]; endPix = nodeHit; len += stepLen(cur, nodeHit); } break; }
            used[nxt] = 1; px.push(nxt); len += stepLen(cur, nxt); prev = cur; cur = nxt;
          }
          if (end < 0) continue;              // 断头（不应出现）
          if (end === nd.id && len < 6) continue; // 很小的自环
          const e = { id: edges.length, a: nd.id, b: end, px, len, aPix: a, bPix: endPix };
          edges.push(e); nd.edges.push(e.id); if (end !== nd.id) nodes[end].edges.push(e.id); else nd.edges.push(e.id);
        }
      }
    }
    return { nodes, edges, w, h };
  }

  // 去掉短毛刺（从端点到分叉点的短边），重建骨架图
  function pruneSpurs(sk, w, h, dt, minLen, rounds) {
    let g = buildGraph(sk, w, h);
    for (let r = 0; r < (rounds || 3); r++) {
      const ndeg = g.nodes.map(n => n.edges.length);
      const spurs = g.edges.filter(e => e.a !== e.b && (ndeg[e.a] === 1 || ndeg[e.b] === 1) && Math.max(ndeg[e.a], ndeg[e.b]) >= 3)
        .sort((p, q) => p.len - q.len);
      let removed = 0;
      for (const e of spurs) {
        const tipN = ndeg[e.a] === 1 ? e.a : e.b, J = tipN === e.a ? e.b : e.a;
        if (ndeg[J] < 3 || ndeg[tipN] !== 1) continue;
        const thr = 1.3 * dt[g.nodes[J].rep] + minLen;
        if (e.len >= thr) continue;
        for (const p of e.px) sk[p] = 0;
        for (const p of g.nodes[tipN].members) sk[p] = 0;
        ndeg[J]--; ndeg[tipN] = 0; removed++;
      }
      if (!removed) break;
      g = buildGraph(sk, w, h);
    }
    return g;
  }

  // 一条边的像素（从节点 from 出发的方向），含两端节点的代表像素
  function edgePixels(g, e, from) {
    const a = e.a === from ? e.a : e.b, b = e.a === from ? e.b : e.a;
    const px = e.a === from ? e.px : e.px.slice().reverse();
    return { pts: [g.nodes[a].rep].concat(px, [g.nodes[b].rep]), to: b };
  }

  // 图中最长路径（端点到端点）
  function longestPath(g) {
    const ends = g.nodes.filter(n => n.edges.length === 1);
    if (!g.edges.length) return null;
    const dijk = (src) => {
      const dist = new Float64Array(g.nodes.length).fill(Infinity), prevE = new Int32Array(g.nodes.length).fill(-1);
      const done = new Uint8Array(g.nodes.length);
      dist[src] = 0;
      for (;;) {
        let u = -1, bd = Infinity;
        for (let i = 0; i < g.nodes.length; i++) if (!done[i] && dist[i] < bd) { bd = dist[i]; u = i; }
        if (u < 0) break;
        done[u] = 1;
        for (const ei of g.nodes[u].edges) {
          const e = g.edges[ei], v = e.a === u ? e.b : e.a;
          if (dist[u] + e.len < dist[v]) { dist[v] = dist[u] + e.len; prevE[v] = ei; }
        }
      }
      return { dist, prevE };
    };
    const start = ends.length ? ends[0].id : g.edges[0].a;
    let r = dijk(start), A = start, bd = -1;
    for (const n of (ends.length ? ends : g.nodes)) if (isFinite(r.dist[n.id]) && r.dist[n.id] > bd) { bd = r.dist[n.id]; A = n.id; }
    r = dijk(A);
    let B = A; bd = -1;
    for (const n of (ends.length ? ends : g.nodes)) if (isFinite(r.dist[n.id]) && r.dist[n.id] > bd) { bd = r.dist[n.id]; B = n.id; }
    if (B === A) {
      // 只有自环：取最长边
      const e = g.edges.reduce((p, q) => (q.len > p.len ? q : p));
      return edgePixels(g, e, e.a).pts;
    }
    const chain = [];
    let v = B;
    while (v !== A) { const e = g.edges[r.prevE[v]]; chain.push({ e, to: v }); v = e.a === v ? e.b : e.a; }
    chain.reverse();
    let pts = [g.nodes[A].rep];
    for (const { e, to } of chain) { const from = e.a === to ? e.b : e.a; const ep = edgePixels(g, e, from).pts; pts = pts.concat(ep.slice(1)); }
    return pts;
  }

  /* ---------- 1. 找四角定位方块（自动识别新旧底板） ---------- */
  function detectMarkers(img) {
    const W = img.width, H = img.height, d = img.data;
    const k = Math.max(1, Math.ceil(Math.max(W, H) / 1000));
    const sw = Math.floor(W / k), sh = Math.floor(H / k);
    const L = new Float32Array(sw * sh), G = new Float32Array(sw * sh);
    const nn = k * k;
    for (let j = 0; j < sh; j++) for (let i = 0; i < sw; i++) {
      let r = 0, g = 0, b = 0;
      for (let yy = 0; yy < k; yy++) {
        let p = ((j * k + yy) * W + i * k) * 4;
        for (let xx = 0; xx < k; xx++, p += 4) { r += d[p]; g += d[p + 1]; b += d[p + 2]; }
      }
      r /= nn; g /= nn; b /= nn;
      L[j * sw + i] = (r + g + b) / 3; G[j * sw + i] = 2 * g - r - b;
    }
    // 局部"纸张亮度"（分块 90 分位），用来适应光照不均
    const nb = 10, bw = Math.ceil(sw / nb), bh = Math.ceil(sh / nb);
    const nbx = Math.ceil(sw / bw), nby = Math.ceil(sh / bh);
    const P = new Float32Array(nbx * nby);
    for (let by = 0; by < nby; by++) for (let bx = 0; bx < nbx; bx++) {
      const vals = [];
      for (let j = by * bh; j < Math.min(sh, (by + 1) * bh); j += 2)
        for (let i = bx * bw; i < Math.min(sw, (bx + 1) * bw); i += 2) vals.push(L[j * sw + i]);
      P[by * nbx + bx] = Math.max(40, quantile(vals, 0.9));
    }
    const paperAt = (i, j) => {
      let fx = (i + 0.5) / bw - 0.5, fy = (j + 0.5) / bh - 0.5;
      fx = Math.max(0, Math.min(nbx - 1, fx)); fy = Math.max(0, Math.min(nby - 1, fy));
      const x0 = Math.min(nbx - 2, fx | 0), y0 = Math.min(nby - 2, fy | 0);
      if (nbx < 2 || nby < 2) return P[0];
      const ax = fx - x0, ay = fy - y0;
      return P[y0 * nbx + x0] * (1 - ax) * (1 - ay) + P[y0 * nbx + x0 + 1] * ax * (1 - ay) +
        P[(y0 + 1) * nbx + x0] * (1 - ax) * ay + P[(y0 + 1) * nbx + x0 + 1] * ax * ay;
    };
    const mask = new Uint8Array(sw * sh);
    for (let j = 0; j < sh; j++) for (let i = 0; i < sw; i++) {
      const p = j * sw + i, pp = paperAt(i, j);
      if (L[p] < 0.5 * pp && G[p] < 0.15 * pp) mask[p] = 1;
    }
    const { comps } = labelComponents(mask, sw, sh, false);
    const cands = [];
    for (let c = 1; c < comps.length; c++) {
      const o = comps[c];
      const bwid = o.maxx - o.minx + 1, bhei = o.maxy - o.miny + 1;
      if (o.area < 25 || bwid < 5 || bhei < 5) continue;
      if (o.minx === 0 || o.miny === 0 || o.maxx === sw - 1 || o.maxy === sh - 1) continue;
      if (Math.max(bwid, bhei) / Math.min(bwid, bhei) > 1.8) continue;
      if (o.area / (bwid * bhei) < 0.38) continue;
      // 中心是否为白（带白心的方块）
      const ci = Math.round(o.cx), cj = Math.round(o.cy);
      let s = 0, n = 0;
      for (let dj = -1; dj <= 1; dj++) for (let di = -1; di <= 1; di++) {
        const ii = ci + di, jj = cj + dj;
        if (ii >= 0 && jj >= 0 && ii < sw && jj < sh) { s += L[jj * sw + ii]; n++; }
      }
      const hole = s / n > 0.55 * paperAt(ci, cj);
      cands.push({ x: (o.cx + 0.5) * k, y: (o.cy + 0.5) * k, area: o.area * k * k, hole });
    }
    cands.sort((a, b) => b.area - a.area);
    const top = cands.slice(0, 12);
    let best = null;
    const n = top.length;
    for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) for (let c = b + 1; c < n; c++) for (let e = c + 1; e < n; e++) {
      const set = [top[a], top[b], top[c], top[e]];
      const holes = set.filter(s => s.hole);
      if (holes.length !== 1 && holes.length !== 2) continue;
      const areas = set.map(s => s.area);
      if (Math.max(...areas) / Math.min(...areas) > 4) continue;
      const mx = set.reduce((s, p) => s + p.x, 0) / 4, my = set.reduce((s, p) => s + p.y, 0) / 4;
      const ordered = set.slice().sort((p, q) => Math.atan2(p.y - my, p.x - mx) - Math.atan2(q.y - my, q.x - mx));
      let ti = ordered.indexOf(holes[0]);
      if (holes.length === 2) {
        const tj = ordered.indexOf(holes[1]);
        if ((tj - ti + 4) % 4 === 1) { /* holes[0] 是左上 */ }
        else if ((ti - tj + 4) % 4 === 1) ti = tj;
        else continue; // 两个白心不相邻
      }
      const q = [0, 1, 2, 3].map(i => ordered[(ti + i) % 4]);
      const dist = (p, r) => Math.hypot(p.x - r.x, p.y - r.y);
      const t = dist(q[0], q[1]), r = dist(q[1], q[2]), bo = dist(q[2], q[3]), l = dist(q[3], q[0]);
      if (Math.min(t, r, bo, l) < 1) continue;
      if (t / bo > 2 || bo / t > 2 || r / l > 2 || l / r > 2) continue;
      const asp = (r + l) / (t + bo);
      if (asp < 0.5 || asp > 2.5) continue;
      const size = areas.reduce((s, v) => s + Math.sqrt(v), 0) / 4;
      const rel = size / ((t + bo) / 2);
      if (rel < 0.03 || rel > 0.14) continue;
      let sign = 0, convex = true;
      for (let i = 0; i < 4; i++) {
        const p0 = q[i], p1 = q[(i + 1) % 4], p2 = q[(i + 2) % 4];
        const cr = (p1.x - p0.x) * (p2.y - p1.y) - (p1.y - p0.y) * (p2.x - p1.x);
        const sg = Math.sign(cr);
        if (!sign) sign = sg; else if (sg !== sign) convex = false;
      }
      if (!convex) continue;
      const score = areas.reduce((s, v) => s + v, 0);
      if (!best || score > best.score) best = { score, pts: q.map(p => [p.x, p.y]), board: holes.length === 2 ? BOARDS.v2 : BOARDS.v1 };
    }
    if (!best) {
      const holeCnt = cands.filter(c => c.hole).length;
      if (cands.length >= 4 && holeCnt === 0)
        throw new Error('找不到带白心的定位方块。请确认底板四个角的黑方块都完整拍进画面，且没有反光。');
      throw new Error('没有找到底板四角的 4 个黑色定位方块。请让 4 个方块都完整进入画面，不要被手指、阴影或反光挡住。');
    }
    return best;
  }

  /* ---------- 2. 精确定位（在拉正坐标中求方块质心，迭代） ---------- */
  function refineMarkers(img, pts, board) {
    let H = homography(board.markers, pts);
    const half = 9, sp = 10, n = half * 2 * sp;
    const rgb = new Float64Array(3);
    let info = [];
    for (let it = 0; it < 3; it++) {
      const np = [];
      info = [];
      for (let m = 0; m < 4; m++) {
        const [cx, cy] = board.markers[m];
        const Ls = new Float32Array(n * n);
        for (let j = 0; j < n; j++) for (let i = 0; i < n; i++) {
          const [X, Y] = applyH(H, cx - half + (i + 0.5) / sp, cy - half + (j + 0.5) / sp);
          sampleRGB(img, X, Y, rgb);
          Ls[j * n + i] = (rgb[0] + rgb[1] + rgb[2]) / 3;
        }
        const Pp = quantile(Ls, 0.85), Dk = quantile(Ls, 0.03);
        const span = Math.max(1, Pp - Dk);
        let sw = 0, sx = 0, sy = 0, cs = 0, cn = 0;
        for (let j = 0; j < n; j++) for (let i = 0; i < n; i++) {
          const x = cx - half + (i + 0.5) / sp, y = cy - half + (j + 0.5) / sp;
          let w = (Pp - Ls[j * n + i]) / span;
          w = w < 0.15 ? 0 : w > 0.85 ? 1 : (w - 0.15) / 0.7;
          if (w) { sw += w; sx += w * x; sy += w * y; }
          if (Math.abs(x - cx) < 1.2 && Math.abs(y - cy) < 1.2) { cs += Ls[j * n + i]; cn++; }
        }
        if (sw < 1) throw new Error('定位方块对比度太低，请在光线更均匀的地方重拍。');
        const c = [sx / sw, sy / sw];
        np.push(applyH(H, c[0], c[1]));
        info.push({ area: sw / (sp * sp), contrast: span, offset: Math.hypot(c[0] - cx, c[1] - cy), holeVal: (cs / cn - Dk) / span });
      }
      pts = np;
      H = homography(board.markers, pts);
    }
    return { H, pts, info };
  }

  /* ---------- 3. 拉正 + 计算"叶片分数" ---------- */
  function rectify(img, H, S, Sd, board) {
    const R = board.region, rgb = new Float64Array(3);
    const W = Math.round((R.x1 - R.x0) * S), Hh = Math.round((R.y1 - R.y0) * S);
    // 纸张亮度图：8mm 分块的 90 分位，再做 3×3 中值
    const B = 8, nbx = Math.ceil((R.x1 - R.x0) / B), nby = Math.ceil((R.y1 - R.y0) / B);
    const pm0 = new Float32Array(nbx * nby);
    for (let by = 0; by < nby; by++) for (let bx = 0; bx < nbx; bx++) {
      const vals = [];
      for (let j = 0; j < 16; j++) for (let i = 0; i < 16; i++) {
        const x = R.x0 + bx * B + (i + 0.5) * B / 16, y = R.y0 + by * B + (j + 0.5) * B / 16;
        if (x > R.x1 || y > R.y1) continue;
        const [X, Y] = applyH(H, x, y);
        sampleRGB(img, X, Y, rgb); vals.push((rgb[0] + rgb[1] + rgb[2]) / 3);
      }
      pm0[by * nbx + bx] = Math.max(30, quantile(vals, 0.9));
    }
    const pm = new Float32Array(nbx * nby);
    for (let by = 0; by < nby; by++) for (let bx = 0; bx < nbx; bx++) {
      const v = [];
      for (let dy = -1; dy <= 1; dy++) for (let dx = -1; dx <= 1; dx++) {
        const xx = bx + dx, yy = by + dy;
        if (xx >= 0 && yy >= 0 && xx < nbx && yy < nby) v.push(pm0[yy * nbx + xx]);
      }
      v.sort((a, b) => a - b); pm[by * nbx + bx] = v[v.length >> 1];
    }
    const paperAt = (x, y) => {
      let fx = (x - R.x0) / B - 0.5, fy = (y - R.y0) / B - 0.5;
      fx = Math.max(0, Math.min(nbx - 1, fx)); fy = Math.max(0, Math.min(nby - 1, fy));
      const x0 = Math.max(0, Math.min(nbx - 2, fx | 0)), y0 = Math.max(0, Math.min(nby - 2, fy | 0));
      const ax = Math.min(1, fx - x0), ay = Math.min(1, fy - y0);
      return pm[y0 * nbx + x0] * (1 - ax) * (1 - ay) + pm[y0 * nbx + x0 + 1] * ax * (1 - ay) +
        pm[(y0 + 1) * nbx + x0] * (1 - ax) * ay + pm[(y0 + 1) * nbx + x0 + 1] * ax * ay;
    };
    const g = board.grid, nm = board.num;
    const sc = new Uint8Array(W * Hh);
    for (let j = 0; j < Hh; j++) {
      const y = R.y0 + (j + 0.5) / S;
      let rowNum = false;
      if (g) { const gy = y - g.y0, ry = gy - Math.floor(gy / g.rh) * g.rh; rowNum = gy >= 0 && gy < g.rh * g.rows && ry >= nm.dy0 && ry < nm.dy1; }
      // 每行先算两端的原图坐标，行内按单应插值（逐像素精确计算）
      for (let i = 0; i < W; i++) {
        const x = R.x0 + (i + 0.5) / S;
        const [X, Y] = applyH(H, x, y);
        sampleRGB(img, X, Y, rgb);
        const P = paperAt(x, y);
        const L = (rgb[0] + rgb[1] + rgb[2]) / 3, exg = (2 * rgb[1] - rgb[0] - rgb[2]) / P;
        let s = 1 - L / P + 0.5 * Math.max(0, exg);
        if (rowNum) {
          const gx = x - g.x0;
          if (gx >= 0 && gx < g.cw * g.cols) {
            const rx = gx - Math.floor(gx / g.cw) * g.cw;
            if (rx >= nm.dx0 && rx < nm.dx1 && exg < 0.08) s = 0; // 印刷的灰色编号，不算叶片
          }
        }
        const v = s * 200;
        sc[j * W + i] = v < 0 ? 0 : v > 255 ? 255 : v;
      }
    }
    // 显示用的彩色拉正图
    const Wd = Math.round((R.x1 - R.x0) * Sd), Hd = Math.round((R.y1 - R.y0) * Sd);
    const disp = new Uint8ClampedArray(Wd * Hd * 4);
    for (let j = 0; j < Hd; j++) for (let i = 0; i < Wd; i++) {
      const [X, Y] = applyH(H, R.x0 + (i + 0.5) / Sd, R.y0 + (j + 0.5) / Sd);
      sampleRGB(img, X, Y, rgb);
      const p = (j * Wd + i) * 4;
      disp[p] = rgb[0]; disp[p + 1] = rgb[1]; disp[p + 2] = rgb[2]; disp[p + 3] = 255;
    }
    return { sc, W, Hh, S, disp: { data: disp, width: Wd, height: Hd, S: Sd } };
  }

  /* ---------- 4. 单片叶子的中脉曲线 ---------- */
  // 局部掩膜 → 粗分辨率骨架 → 最长路径（全分辨率坐标）
  function skeletonPath(loc, bw, bh, ox, oy, q, S) {
    const cw = Math.ceil(bw / q) + 2, ch = Math.ceil(bh / q) + 2;
    const cm = new Uint8Array(cw * ch);
    const half = q * q / 2;
    for (let cy = 1; cy < ch - 1; cy++) for (let cx = 1; cx < cw - 1; cx++) {
      let c = 0;
      for (let yy = 0; yy < q; yy++) {
        const y = (cy - 1) * q + yy; if (y >= bh) break;
        for (let xx = 0; xx < q; xx++) { const x = (cx - 1) * q + xx; if (x < bw && loc[y * bw + x] === 1) c++; }
      }
      if (c >= half) cm[cy * cw + cx] = 1;
    }
    const dt = chamferDT(cm, cw, ch);
    const sk = thin(cm.slice(), cw, ch);
    const g = pruneSpurs(sk, cw, ch, dt, 0.5 * S / q, 4);
    const path = longestPath(g);
    if (!path || path.length < 3) return null;
    return path.map(p => {
      const cx = p % cw, cy = (p / cw) | 0;
      return [ox + (cx - 1) * q + (q - 1) / 2, oy + (cy - 1) * q + (q - 1) / 2, dt[p] * q];
    });
  }

  // 参数曲线：x(t), y(t) 多项式；超出拟合范围的部分按端部平均曲率沿圆弧延长
  function makeCurve(ts, xs, ys, deg, S) {
    const fx = fitPoly(ts, xs, deg), fy = fitPoly(ts, ys, deg);
    let t0 = Infinity, t1 = -Infinity; for (const t of ts) { if (t < t0) t0 = t; if (t > t1) t1 = t; }
    const raw = (t) => {
      const dx = fx.d(t), dy = fy.d(t), l = Math.hypot(dx, dy) || 1;
      return [fx.f(t), fy.f(t), dx / l, dy / l];
    };
    const kMax = 1 / (4 * (S || 10));
    const endInfo = (te, ti) => {
      const a = raw(te), b = raw(ti);
      let dphi = Math.atan2(a[3], a[2]) - Math.atan2(b[3], b[2]);
      while (dphi > Math.PI) dphi -= 2 * Math.PI; while (dphi < -Math.PI) dphi += 2 * Math.PI;
      let k = dphi / (te - ti); // 沿 t 增加方向的转角速率
      if (!isFinite(k)) k = 0;
      k = Math.max(-kMax, Math.min(kMax, k));
      return { p: a, k };
    };
    // 端部延长用整条中线的平均弯曲率（比只看末端稳定，反光/模糊时不容易拐偏）
    const kAvg = endInfo(t1, t0).k;
    const E0 = { p: raw(t0), k: kAvg }, E1 = { p: raw(t1), k: kAvg };
    const arcExt = (E, d) => {
      const [x, y, tx, ty] = E.p, k = E.k, phi0 = Math.atan2(ty, tx);
      if (Math.abs(k * d) < 1e-6) return [x + d * tx, y + d * ty, tx, ty];
      const phi = phi0 + k * d;
      return [x + (Math.sin(phi) - Math.sin(phi0)) / k, y - (Math.cos(phi) - Math.cos(phi0)) / k, Math.cos(phi), Math.sin(phi)];
    };
    return {
      t0, t1,
      at(t) {
        if (t < t0) return arcExt(E0, t - t0);
        if (t > t1) return arcExt(E1, t - t1);
        return raw(t);
      },
    };
  }
  // 卷曲模式用的中线：逐段局部二次拟合（窗口 ±h），能跟住 C 形、近乎成环、S 形等任意弯法
  function makeLocalCurve(ts, xs, ys, h, S) {
    const n = ts.length, ord = Array.from({ length: n }, (_, i) => i).sort((a, b) => ts[a] - ts[b]);
    const T = ord.map(i => ts[i]), X = ord.map(i => xs[i]), Y = ord.map(i => ys[i]);
    const t0 = T[0], t1 = T[n - 1], step = 0.5;
    const M = Math.max(2, Math.ceil((t1 - t0) / step) + 1);
    const tab = new Float64Array(4 * M);
    let lo = 0, hi = 0;
    for (let m = 0; m < M; m++) {
      const t = Math.min(t1, t0 + m * step);
      let hh = h;
      for (let tries = 0; tries < 4; tries++) {
        while (lo < n && T[lo] < t - hh) lo++;
        while (lo > 0 && T[lo - 1] >= t - hh) lo--;
        hi = lo; while (hi < n && T[hi] <= t + hh) hi++;
        if (hi - lo >= 6) break;
        hh *= 1.6;
      }
      let s0 = 0, s1 = 0, s2 = 0, s3 = 0, s4 = 0, bx0 = 0, bx1 = 0, bx2 = 0, by0 = 0, by1 = 0, by2 = 0;
      for (let i = lo; i < hi; i++) {
        const d = T[i] - t, u = Math.abs(d) / hh, wgt = u >= 1 ? 0 : Math.pow(1 - u * u * u, 3);
        if (!wgt) continue;
        const d2 = d * d;
        s0 += wgt; s1 += wgt * d; s2 += wgt * d2; s3 += wgt * d2 * d; s4 += wgt * d2 * d2;
        bx0 += wgt * X[i]; bx1 += wgt * X[i] * d; bx2 += wgt * X[i] * d2;
        by0 += wgt * Y[i]; by1 += wgt * Y[i] * d; by2 += wgt * Y[i] * d2;
      }
      let ax, ay;
      try {
        const A = [[s0, s1, s2], [s1, s2, s3], [s2, s3, s4]];
        ax = solveLinear(A, [bx0, bx1, bx2]); ay = solveLinear(A, [by0, by1, by2]);
      } catch (e) { ax = [bx0 / s0, 0, 0]; ay = [by0 / s0, 0, 0]; }
      tab[4 * m] = ax[0]; tab[4 * m + 1] = ay[0]; tab[4 * m + 2] = ax[1]; tab[4 * m + 3] = ay[1];
    }
    const raw = (t) => {
      const f = Math.max(0, Math.min(M - 1, (t - t0) / step)), m = Math.min(M - 2, Math.floor(f)), r = f - m;
      const g = (k) => tab[4 * m + k] + r * (tab[4 * (m + 1) + k] - tab[4 * m + k]);
      const dx = g(2), dy = g(3), l = Math.hypot(dx, dy) || 1;
      return [g(0), g(1), dx / l, dy / l];
    };
    const kMax = 1 / (2 * (S || 10));
    const endK = (te, ti) => {
      const a = raw(te), b = raw(ti);
      let d = Math.atan2(a[3], a[2]) - Math.atan2(b[3], b[2]);
      while (d > Math.PI) d -= 2 * Math.PI; while (d < -Math.PI) d += 2 * Math.PI;
      const k = d / (te - ti);
      return isFinite(k) ? Math.max(-kMax, Math.min(kMax, k)) : 0;
    };
    const sp = Math.min(2 * h, 0.4 * (t1 - t0));
    const E0 = { p: raw(t0), k: endK(t0, t0 + sp) }, E1 = { p: raw(t1), k: endK(t1, t1 - sp) };
    const arcExt = (E, d) => {
      const [x, y, tx, ty] = E.p, k = E.k, phi0 = Math.atan2(ty, tx);
      if (Math.abs(k * d) < 1e-6) return [x + d * tx, y + d * ty, tx, ty];
      const phi = phi0 + k * d;
      return [x + (Math.sin(phi) - Math.sin(phi0)) / k, y - (Math.cos(phi) - Math.cos(phi0)) / k, Math.cos(phi), Math.sin(phi)];
    };
    return { t0, t1, at(t) { if (t < t0) return arcExt(E0, t - t0); if (t > t1) return arcExt(E1, t - t1); return raw(t); } };
  }
  // 折线各段转角绝对值之和（S 形也算弯）
  function turningAbs(xs, ys) {
    const n = xs.length; if (n < 6) return 0;
    const seg = Math.max(2, Math.floor(n / 12));
    let tot = 0, prev = null;
    for (let i = 0; i + seg < n; i += seg) {
      const a = Math.atan2(ys[i + seg] - ys[i], xs[i + seg] - xs[i]);
      if (prev !== null) { let d = a - prev; while (d > Math.PI) d -= 2 * Math.PI; while (d < -Math.PI) d += 2 * Math.PI; tot += Math.abs(d); }
      prev = a;
    }
    return tot;
  }
  // 折线的总转角（弧度），用来决定多项式阶数
  function turning(xs, ys) {
    const n = xs.length; if (n < 6) return 0;
    const seg = Math.max(2, Math.floor(n / 6));
    let tot = 0, prev = null;
    for (let i = 0; i + seg < n; i += seg) {
      const a = Math.atan2(ys[i + seg] - ys[i], xs[i + seg] - xs[i]);
      if (prev !== null) { let d = a - prev; while (d > Math.PI) d -= 2 * Math.PI; while (d < -Math.PI) d += 2 * Math.PI; tot += d; }
      prev = a;
    }
    return Math.abs(tot);
  }
  const degFor = (turn, npts) => Math.min(turn < 0.35 ? 2 : turn < 0.9 ? 3 : turn < 1.6 ? 4 : 5, Math.max(1, Math.floor(npts / 6)));

  /* ---------- 5. 测量单片叶子 ---------- */
  // ctx: {sc, lab, W, Hh, S, q, paperLev, board}; id: 该叶在 lab 中的编号; bb: 包围盒
  // opt.orient: 'left'（叶柄朝左摆放）| 'auto'（钝端为叶基）| [x,y]（靠近该点的一端为叶基，像素坐标）
  function measureLeaf(ctx, id, bb, opt) {
    const { sc, lab, W, Hh, S, paperLev } = ctx;
    const pad = 2;
    const ox = Math.max(0, bb.minx - pad), oy = Math.max(0, bb.miny - pad);
    const bw = Math.min(W - 1, bb.maxx + pad) - ox + 1, bh = Math.min(Hh - 1, bb.maxy + pad) - oy + 1;
    // 填洞（叶面反光造成的亮斑）
    const loc = new Uint8Array(bw * bh);
    for (let y = 0; y < bh; y++) for (let x = 0; x < bw; x++) if (lab[(y + oy) * W + x + ox] === id) loc[y * bw + x] = 1;
    const st = new Int32Array(bw * bh); let sp = 0;
    const pushIf = (x, y) => { const p = y * bw + x; if (!loc[p]) { loc[p] = 2; st[sp++] = p; } };
    for (let x = 0; x < bw; x++) { pushIf(x, 0); pushIf(x, bh - 1); }
    for (let y = 0; y < bh; y++) { pushIf(0, y); pushIf(bw - 1, y); }
    while (sp) {
      const p = st[--sp], y = (p / bw) | 0, x = p - y * bw;
      if (x > 0) pushIf(x - 1, y); if (x < bw - 1) pushIf(x + 1, y);
      if (y > 0) pushIf(x, y - 1); if (y < bh - 1) pushIf(x, y + 1);
    }
    let n = 0, mx = 0, my = 0;
    const vals = [];
    for (let y = 0; y < bh; y++) for (let x = 0; x < bw; x++) {
      const p = y * bw + x, qq = (y + oy) * W + x + ox;
      if (loc[p] === 0) { if (lab[qq] === 0) { lab[qq] = id; loc[p] = 1; } else loc[p] = 2; }
      if (loc[p] === 1) { n++; mx += x + ox; my += y + oy; vals.push(sc[qq]); }
    }
    mx /= n; my /= n;
    const leafLev = quantile(vals, 0.6);
    const Te = 0.5 * (leafLev + paperLev);

    const inside = (x, y) => {
      const xi = Math.round(x), yi = Math.round(y);
      return xi >= 0 && yi >= 0 && xi < W && yi < Hh && lab[yi * W + xi] === id;
    };
    // 只看本叶和背景：别的叶子、枝干的像素当作 0
    const own = (p) => { const l = lab[p]; return l === id || l === 0 ? sc[p] : 0; };
    const samp = (x, y) => {
      if (x < 0) x = 0; else if (x > W - 1.001) x = W - 1.001;
      if (y < 0) y = 0; else if (y > Hh - 1.001) y = Hh - 1.001;
      const i0 = x | 0, j0 = y | 0, fx = x - i0, fy = y - j0, p = j0 * W + i0;
      return own(p) * (1 - fx) * (1 - fy) + own(p + 1) * fx * (1 - fy) + own(p + W) * (1 - fx) * fy + own(p + W + 1) * fx * fy;
    };
    const maxR = 4 * S;
    const edge = (px, py, nx, ny, dir) => {
      let r = 0;
      while (r < maxR) {
        const rr = r + 0.5;
        if (!inside(px + dir * nx * rr, py + dir * ny * rr)) break;
        r = rr;
      }
      if (r >= maxR) return r;
      let prevR = r + 3, prevV = samp(px + dir * nx * prevR, py + dir * ny * prevR);
      for (let rr = r + 2.9; rr >= Math.max(0, r - 3); rr -= 0.1) {
        const v = samp(px + dir * nx * rr, py + dir * ny * rr);
        if (v >= Te && prevV < Te) return rr + (v - Te) / (v - prevV) * (prevR - rr);
        prevV = v; prevR = rr;
      }
      return r + 0.25;
    };

    // 初始中线：骨架最长路径；失败时退回主方向直线
    let path = skeletonPath(loc, bw, bh, ox, oy, ctx.q, S);
    if (!path || path.length < 4) {
      let cxx = 0, cyy = 0, cxy = 0, umin = Infinity, umax = -Infinity;
      for (let y = 0; y < bh; y++) for (let x = 0; x < bw; x++) if (loc[y * bw + x] === 1) {
        const dx = x + ox - mx, dy = y + oy - my; cxx += dx * dx; cyy += dy * dy; cxy += dx * dy;
      }
      const th = 0.5 * Math.atan2(2 * cxy, cxx - cyy), e = [Math.cos(th), Math.sin(th)];
      for (let y = 0; y < bh; y++) for (let x = 0; x < bw; x++) if (loc[y * bw + x] === 1) {
        const u = (x + ox - mx) * e[0] + (y + oy - my) * e[1]; if (u < umin) umin = u; if (u > umax) umax = u;
      }
      path = [];
      for (let u = umin; u <= umax; u += 1) path.push([mx + u * e[0], my + u * e[1], 1]);
    }
    // 去掉两端（骨架在钝端会分叉），拟合参数曲线
    const pl = [0];
    for (let i = 1; i < path.length; i++) pl.push(pl[i - 1] + Math.hypot(path[i][0] - path[i - 1][0], path[i][1] - path[i - 1][1]));
    const Lp = pl[pl.length - 1];
    let hw = 0; for (const p of path) hw = Math.max(hw, p[2]);
    const trim = Math.min(0.25 * Lp, Math.max(hw, 0.5 * S));
    let ts = [], xs = [], ys = [];
    for (let i = 0; i < path.length; i++) if (pl[i] >= trim && pl[i] <= Lp - trim) { ts.push(pl[i]); xs.push(path[i][0]); ys.push(path[i][1]); }
    if (ts.length < 4) { ts = pl.slice(); xs = path.map(p => p[0]); ys = path.map(p => p[1]); }
    let turn = turning(xs, ys);
    const curl = !!ctx.curl;
    let cv = curl ? makeLocalCurve(ts, xs, ys, 1.5 * S, S) : makeCurve(ts, xs, ys, degFor(turn, ts.length), S);

    // 沿曲线从 tFrom 走到 tTo，找分数掉到 lev 以下的位置（叶尖/叶基）
    const sw = Math.max(3, Math.round(0.4 * S));
    const endSearch = (cv, tFrom, tTo, lev) => {
      const dir = tTo > tFrom ? 1 : -1;
      let prevT = null, prevV = null, lastIn = tFrom;
      for (let t = tFrom; dir > 0 ? t <= tTo : t >= tTo; t += 0.1 * dir) {
        const [px, py, tx, ty] = cv.at(t);
        const nx = -ty, ny = tx;
        let best = 0;
        for (let r = -sw; r <= sw; r += 0.5) best = Math.max(best, samp(px + nx * r, py + ny * r));
        if (inside(px, py)) lastIn = t;
        if (prevV !== null && prevV >= lev && best < lev) return prevT + (prevV - lev) / (prevV - best) * (t - prevT);
        prevT = t; prevV = best;
      }
      return lastIn;
    };
    const levAt = (f) => paperLev + f * (leafLev - paperLev);
    // 沿曲线往外，叶片轮廓最远能到哪（中间有反光缺口也不停）
    const maskExt = (cv, tFrom, tTo) => {
      const dir = tTo > tFrom ? 1 : -1;
      let last = tFrom;
      for (let t = tFrom; dir > 0 ? t <= tTo : t >= tTo; t += 0.25 * dir) {
        const [px, py, tx, ty] = cv.at(t);
        for (let r = -sw; r <= sw; r += 1) if (inside(px - ty * r, py + tx * r)) { last = t; break; }
        if (Math.abs(t - last) > 0.6 * S) break; // 空出一段就停（卷曲叶不会绕回到自己身上）
      }
      return last;
    };

    let N, tB, tT;
    const stations = (cv, tB, tT) => {
      N = Math.max(10, Math.ceil((tT - tB) / (0.05 * S)) + 1);
      const dt = (tT - tB) / (N - 1);
      const P = new Float64Array(2 * N), E = new Float64Array(4 * N), w = new Float64Array(N), nrm = new Float64Array(2 * N), T = new Float64Array(N), RP = new Float64Array(N), RN = new Float64Array(N);
      for (let k = 0; k < N; k++) {
        const t = tB + k * dt;
        const [px, py, tx, ty] = cv.at(t);
        const nx = -ty, ny = tx;
        T[k] = t; P[2 * k] = px; P[2 * k + 1] = py; nrm[2 * k] = nx; nrm[2 * k + 1] = ny;
        if (inside(px, py)) {
          const rp = edge(px, py, nx, ny, 1), rn = edge(px, py, nx, ny, -1);
          E[4 * k] = px + nx * rp; E[4 * k + 1] = py + ny * rp;
          E[4 * k + 2] = px - nx * rn; E[4 * k + 3] = py - ny * rn;
          w[k] = rp + rn; RP[k] = rp; RN[k] = rn;
        } else {
          E[4 * k] = E[4 * k + 2] = px; E[4 * k + 1] = E[4 * k + 3] = py;
        }
      }
      return { P, E, w, nrm, T, RP, RN };
    };
    const ext = trim + 2 * S;
    const mid = 0.5 * (cv.t0 + cv.t1);
    let xT = maskExt(cv, mid, cv.t1 + ext), xB = maskExt(cv, mid, cv.t0 - ext);
    tT = endSearch(cv, Math.max(mid, xT - 0.3 * S), xT + 1.0 * S, levAt(0.3));
    tB = endSearch(cv, Math.min(mid, xB + 0.3 * S), xB - 1.0 * S, levAt(0.3));
    let st1 = stations(cv, tB, tT);
    // 用左右边缘中点重新拟合中线
    let wmax0 = 0; for (let k = 0; k < N; k++) wmax0 = Math.max(wmax0, st1.w[k]);
    const rt = [], rx = [], ry = [];
    // 单侧突然凹进去（反光缺口、虫咬）的位置不参与中线拟合
    const hwin = Math.max(2, Math.round(0.75 / 0.05));
    const medWin = (A, k) => { const a = []; for (let j = Math.max(0, k - hwin); j <= Math.min(N - 1, k + hwin); j++) a.push(A[j]); a.sort((x, y) => x - y); return a[a.length >> 1]; };
    for (let k = 0; k < N; k++) {
      if (st1.w[k] < 0.2 * wmax0) continue;
      if (Math.abs(st1.RP[k] - medWin(st1.RP, k)) > 0.12 * wmax0 || Math.abs(st1.RN[k] - medWin(st1.RN, k)) > 0.12 * wmax0) continue;
      rt.push(st1.T[k]); rx.push(0.5 * (st1.E[4 * k] + st1.E[4 * k + 2])); ry.push(0.5 * (st1.E[4 * k + 1] + st1.E[4 * k + 3]));
    }
    let turnAbs = turningAbs(xs, ys);
    if (rt.length >= 12) {
      turn = turning(rx, ry); turnAbs = turningAbs(rx, ry);
      cv = curl ? makeLocalCurve(rt, rx, ry, 1.0 * S, S) : makeCurve(rt, rx, ry, degFor(turn, rt.length), S);
    }
    // 两端：尖端用较低阈值（细尖在模糊下对比度会变低），钝端用半高
    const bluntAt = (k0, dk) => { let k = k0, s = 0; while (k >= 0 && k < N && s < 1.0 * S) { k += dk; s += 0.05 * S; } k = Math.max(0, Math.min(N - 1, k)); return st1.w[k] > 0.5 * wmax0; };
    const fT = bluntAt(N - 1, -1) ? 0.5 : 0.3, fB = bluntAt(0, 1) ? 0.5 : 0.3;
    const mid2 = 0.5 * (cv.t0 + cv.t1);
    xT = maskExt(cv, mid2, tT + 1.5 * S); xB = maskExt(cv, mid2, tB - 1.5 * S);
    tT = endSearch(cv, Math.max(mid2, xT - 0.3 * S), xT + 1.0 * S, levAt(fT));
    tB = endSearch(cv, Math.min(mid2, xB + 0.3 * S), xB - 1.0 * S, levAt(fB));
    // 两端按"卡尺"取：沿端部方向，叶片轮廓最远的那一点（斜切的叶基、偏在一侧的小尖头也能量到）
    const farthest = (t, dir) => {
      const [px, py, tx, ty] = cv.at(t);
      const ux = tx * dir, uy = ty * dir, Rr = Math.ceil((curl ? 0.8 : 1.5) * S), lat = (curl ? 0.5 : 0.6) * wmax0 + 1;
      let best = 0, bx = -1, by = -1;
      for (let y = Math.max(0, Math.floor(py - Rr)); y <= Math.min(Hh - 1, Math.ceil(py + Rr)); y++)
        for (let x = Math.max(0, Math.floor(px - Rr)); x <= Math.min(W - 1, Math.ceil(px + Rr)); x++) {
          if (lab[y * W + x] !== id) continue;
          const pr = (x - px) * ux + (y - py) * uy, la = Math.abs(-(x - px) * uy + (y - py) * ux);
          if (la <= lat && pr > best) { best = pr; bx = x; by = y; }
        }
      if (bx < 0) return t;
      // 从最远像素沿该方向找半高边界（亚像素）
      let prev = samp(bx, by), extra = 0;
      for (let r = 0.1; r <= 2.5; r += 0.1) {
        const v = samp(bx + ux * r, by + uy * r);
        if (prev >= Te && v < Te) { extra = r - 0.1 + (prev - Te) / Math.max(1e-6, prev - v) * 0.1; break; }
        prev = v;
      }
      const tt = t + dir * (best + extra);
      return dir > 0 ? Math.max(t, tt) : Math.min(t, tt);
    };
    tT = farthest(tT, 1); tB = farthest(tB, -1);
    // 从枝条上拆下的叶子：叶基就是枝干表面的切点
    const o = opt && opt.orient;
    if (Array.isArray(o)) {
      const near = (t0) => { let bt = t0, bd = Infinity; for (let t = t0 - 1.5 * S; t <= t0 + 1.5 * S; t += 0.1) { const p = cv.at(t), d = Math.hypot(p[0] - o[0], p[1] - o[1]); if (d < bd) { bd = d; bt = t; } } return [bt, bd]; };
      const [b1, d1] = near(tB), [b2, d2] = near(tT);
      if (d1 <= d2 && d1 < 0.5 * S) tB = b1; else if (d2 < d1 && d2 < 0.5 * S) tT = b2;
    }
    // 叶端是不是顶在别的叶片上（被压住/挨着时长度可能被截短）。整枝拆下的叶基贴着枝干是正常的，不算
    const touchAt = (t, dir) => {
      const [px, py, tx, ty] = cv.at(t), ux = tx * dir, uy = ty * dir, Rr = 0.6 * S, lat = 0.6 * wmax0 + 1;
      for (let y = Math.max(0, Math.floor(py - Rr)); y <= Math.min(Hh - 1, Math.ceil(py + Rr)); y++)
        for (let x = Math.max(0, Math.floor(px - Rr)); x <= Math.min(W - 1, Math.ceil(px + Rr)); x++) {
          const v = lab[y * W + x];
          if (v === 0 || v === id) continue;
          const pr = (x - px) * ux + (y - py) * uy, la = Math.abs(-(x - px) * uy + (y - py) * ux);
          if (pr > -0.1 * S && pr <= Rr && la <= lat) return true;
        }
      return false;
    };
    let touch = false;
    {
      let skipB = false, skipT = false;
      if (Array.isArray(o)) {
        const pb = cv.at(tB), pt = cv.at(tT);
        if (Math.hypot(pb[0] - o[0], pb[1] - o[1]) <= Math.hypot(pt[0] - o[0], pt[1] - o[1])) skipB = true; else skipT = true;
      }
      touch = (!skipT && touchAt(tT, 1)) || (!skipB && touchAt(tB, -1));
    }
    st1 = stations(cv, tB, tT);
    let { P, E, w } = st1;

    // 方向：哪一端算叶基（起点）
    let rev = false;
    if (o === 'left') rev = P[0] > P[2 * N - 2];
    else if (Array.isArray(o)) rev = Math.hypot(P[0] - o[0], P[1] - o[1]) > Math.hypot(P[2 * N - 2] - o[0], P[2 * N - 1] - o[1]);
    else if (o === 'auto') {
      let wm = 0; for (let k = 0; k < N; k++) wm = Math.max(wm, w[k]);
      let kb = 0; while (kb < N && w[kb] < 0.7 * wm) kb++;
      let kt = N - 1; while (kt > 0 && w[kt] < 0.7 * wm) kt--;
      rev = kb > (N - 1 - kt);
    }
    if (rev) {
      const P2 = new Float64Array(2 * N), E2 = new Float64Array(4 * N), w2 = new Float64Array(N), n2 = new Float64Array(2 * N);
      for (let k = 0; k < N; k++) {
        const j = N - 1 - k;
        P2[2 * k] = P[2 * j]; P2[2 * k + 1] = P[2 * j + 1];
        E2[4 * k] = E[4 * j + 2]; E2[4 * k + 1] = E[4 * j + 3]; E2[4 * k + 2] = E[4 * j]; E2[4 * k + 3] = E[4 * j + 1];
        w2[k] = w[j]; n2[2 * k] = -st1.nrm[2 * j]; n2[2 * k + 1] = -st1.nrm[2 * j + 1];
      }
      P = P2; E = E2; w = w2; st1.nrm = n2;
    }

    // 阴影/翘起检查、模糊度
    const off = 0.3 * S;
    let sPos = 0, sNeg = 0, cntS = 0;
    let wm = 0; for (let k = 0; k < N; k++) wm = Math.max(wm, w[k]);
    const blurs = [];
    const lev25 = levAt(0.25), lev75 = levAt(0.75);
    for (let k = 0; k < N; k++) {
      if (w[k] < 0.6 * wm) continue;
      const nx = st1.nrm[2 * k], ny = st1.nrm[2 * k + 1];
      const ax = E[4 * k] + nx * off, ay = E[4 * k + 1] + ny * off;
      const bx = E[4 * k + 2] - nx * off, by = E[4 * k + 3] - ny * off;
      const ia = Math.round(ay) * W + Math.round(ax), ib = Math.round(by) * W + Math.round(bx);
      if (ax >= 0 && bx >= 0 && ay >= 0 && by >= 0 && ax < W && bx < W && ay < Hh && by < Hh && lab[ia] === 0 && lab[ib] === 0) { sPos += samp(ax, ay); sNeg += samp(bx, by); cntS++; }
      if (k % 7 === 0) {
        // 边缘 25%→75% 过渡宽度
        let r25 = null, r75 = null, prev = samp(E[4 * k] + nx * 3, E[4 * k + 1] + ny * 3);
        for (let r = 2.9; r >= -3; r -= 0.1) {
          const v = samp(E[4 * k] + nx * r, E[4 * k + 1] + ny * r);
          if (r25 === null && v >= lev25 && prev < lev25) r25 = r;
          if (r75 === null && v >= lev75 && prev < lev75) { r75 = r; break; }
          prev = v;
        }
        if (r25 !== null && r75 !== null) blurs.push((r25 - r75) / S);
      }
    }
    const shadow = cntS ? (Math.max(sPos, sNeg) / cntS - paperLev) / 200 : 0;
    // 中线有没有跟住叶形：离中线超过"半个最大宽度"的叶片像素占比（S 形被拉直量时会很大）
    let uncov = 0;
    {
      const sp = Math.max(1, Math.round(0.5 / 0.05)), qx = [], qy = [];
      for (let k = 0; k < N; k += sp) { qx.push(P[2 * k]); qy.push(P[2 * k + 1]); }
      qx.push(P[2 * N - 2]); qy.push(P[2 * N - 1]);
      const lim = 0.5 * wm + 0.4 * S, lim2 = lim * lim, stp = Math.max(1, Math.round(S / 8));
      let tot = 0, bad = 0;
      for (let y = bb.miny; y <= bb.maxy; y += stp) for (let x = bb.minx; x <= bb.maxx; x += stp) {
        if (lab[y * W + x] !== id) continue;
        tot++;
        let ok = false;
        for (let j = 0; j < qx.length; j++) { const dx = x - qx[j], dy = y - qy[j]; if (dx * dx + dy * dy <= lim2) { ok = true; break; } }
        if (!ok) bad++;
      }
      uncov = tot ? bad / tot : 0;
    }

    const R = ctx.board.region;
    const toMM = (px, py) => [R.x0 + (px + 0.5) / S, R.y0 + (py + 0.5) / S];
    const ptsNom = new Float64Array(2 * N), edgeNom = new Float64Array(4 * N);
    for (let k = 0; k < N; k++) {
      const a = toMM(P[2 * k], P[2 * k + 1]); ptsNom[2 * k] = a[0]; ptsNom[2 * k + 1] = a[1];
      const b = toMM(E[4 * k], E[4 * k + 1]), c = toMM(E[4 * k + 2], E[4 * k + 3]);
      edgeNom[4 * k] = b[0]; edgeNom[4 * k + 1] = b[1]; edgeNom[4 * k + 2] = c[0]; edgeNom[4 * k + 3] = c[1];
    }
    const bb2 = [toMM(bb.minx - 0.5, bb.miny - 0.5), toMM(bb.maxx + 0.5, bb.maxy + 0.5)];
    return {
      N, ptsNom, edgeNom, bboxMM: [bb2[0][0], bb2[0][1], bb2[1][0], bb2[1][1]],
      cxMM: R.x0 + (mx + 0.5) / S, cyMM: R.y0 + (my + 0.5) / S,
      shadow, blur: blurs.length ? quantile(blurs, 0.5) : null, turn, turnAbs, curl, uncov, touch,
      reversed: false, cutMode: 'auto', cutIdx: 0, deleted: false, flags: [],
    };
  }

  /* ---------- 6. 相连物体（枝条、粘在一起的叶子）拆成单片 ---------- */
  // 在粗分辨率骨架图上：从每个叶尖（端点）沿骨架往里走，
  // 走到"叶基细颈"（宽度先变窄、再在枝干处变宽）就停；穿过交叉点时选最顺的方向继续。
  // 返回 {simple:true} 表示就是一片叶子；否则返回叶片列表（全分辨率像素路径 + 切点）
  function analyzeComponent(ctx, comp) {
    const { lab, W, Hh, S, q } = ctx;
    const pad = 2;
    const ox = Math.max(0, comp.minx - pad), oy = Math.max(0, comp.miny - pad);
    const bw = Math.min(W - 1, comp.maxx + pad) - ox + 1, bh = Math.min(Hh - 1, comp.maxy + pad) - oy + 1;
    const cw = Math.ceil(bw / q) + 2, ch = Math.ceil(bh / q) + 2;
    const cm = new Uint8Array(cw * ch), half = q * q / 2;
    for (let cy = 1; cy < ch - 1; cy++) for (let cx = 1; cx < cw - 1; cx++) {
      let c = 0;
      for (let yy = 0; yy < q; yy++) {
        const y = oy + (cy - 1) * q + yy; if (y >= oy + bh) break;
        for (let xx = 0; xx < q; xx++) { const x = ox + (cx - 1) * q + xx; if (x < ox + bw && lab[y * W + x] === comp.id) c++; }
      }
      if (c >= half) cm[cy * cw + cx] = 1;
    }
    // 填洞
    {
      const vis = new Uint8Array(cw * ch), st = [];
      for (let x = 0; x < cw; x++) { st.push(x, (ch - 1) * cw + x); }
      for (let y = 0; y < ch; y++) { st.push(y * cw, y * cw + cw - 1); }
      while (st.length) {
        const p = st.pop(); if (vis[p] || cm[p]) continue; vis[p] = 1;
        const x = p % cw, y = (p / cw) | 0;
        if (x > 0) st.push(p - 1); if (x < cw - 1) st.push(p + 1); if (y > 0) st.push(p - cw); if (y < ch - 1) st.push(p + cw);
      }
      for (let p = 0; p < cw * ch; p++) if (!cm[p] && !vis[p]) cm[p] = 1;
    }
    const ppm = S / q; // 粗图每毫米像素
    const dt = chamferDT(cm, cw, ch);
    const sk = thin(cm.slice(), cw, ch);
    const g = pruneSpurs(sk, cw, ch, dt, 0.6 * ppm, 4);
    const deg = g.nodes.map(n => n.edges.length);
    const ends = g.nodes.filter(n => deg[n.id] === 1);
    const junc = g.nodes.filter(n => deg[n.id] >= 3);
    if (ends.length <= 2 && !junc.length) return { simple: true };

    const P = (p) => [p % cw, (p / cw) | 0];
    const dirAt = (pts, i0, i1) => { const a = P(pts[i0]), b = P(pts[i1]); const l = Math.hypot(b[0] - a[0], b[1] - a[1]) || 1; return [(b[0] - a[0]) / l, (b[1] - a[1]) / l]; };
    const look = Math.max(3, Math.round(1.5 * ppm));
    const medDT = (pts) => quantile(pts.map(p => dt[p]), 0.5);

    // 叶基细颈：路径后段宽度最小处，之后宽度明显变大（进入枝干），且离路径末端不远
    const findNeck = (pts) => {
      const n = pts.length; if (n < 8) return -1;
      const s = [0]; for (let i = 1; i < n; i++) { const a = P(pts[i - 1]), b = P(pts[i]); s.push(s[i - 1] + Math.hypot(b[0] - a[0], b[1] - a[1])); }
      const raw = pts.map(p => 2 * dt[p]);
      const wv = raw.map((_, i) => { let a = 0, c = 0; for (let j = Math.max(0, i - 2); j <= Math.min(n - 1, i + 2); j++) { a += raw[j]; c++; } return a / c; });
      const L = s[n - 1];
      const plateau = quantile(wv.filter((_, i) => s[i] > 0.15 * L && s[i] < 0.75 * L), 0.75) || quantile(wv, 0.75);
      let imin = -1, vmin = Infinity;
      for (let i = 0; i < n; i++) if (s[i] >= 0.35 * L && wv[i] < vmin) { vmin = wv[i]; imin = i; }
      if (imin < 0 || vmin > 0.72 * plateau) return -1;
      let after = 0; for (let i = imin; i < n; i++) after = Math.max(after, wv[i]);
      if (after < 1.3 * vmin) return -1;
      if (L - s[imin] > Math.max(3 * ppm, 3 * dt[pts[n - 1]])) return -1;
      let j = imin; while (j + 1 < n && wv[j + 1] <= vmin * 1.1 + 0.5) j++;
      return j;
    };

    // 叶基在枝干表面的位置：取交点 J 处另外几条边里最粗的两条当枝干，拟合直线，半宽取其中位 DT
    const stemSurfaceCut = (pts, J, lastEdge) => {
      if (J < 0) return null;
      const r0 = dt[g.nodes[J].rep];
      const others = g.nodes[J].edges.filter(ei => !lastEdge || ei !== lastEdge.id).map(ei => {
        const ps = edgePixels(g, g.edges[ei], J).pts;
        const far = ps.slice(Math.min(ps.length - 1, Math.ceil(r0) + 1), Math.ceil(r0) + 1 + Math.round(3 * ppm));
        return { far, md: far.length ? quantile(far.map(p => dt[p]), 0.5) : 0 };
      }).filter(o => o.far.length >= 2).sort((a, b) => b.md - a.md).slice(0, 2);
      if (!others.length) return null;
      const sp = []; others.forEach(o => o.far.forEach(p => sp.push(P(p))));
      const hs = others.reduce((a, o) => a + o.md, 0) / others.length;
      if (sp.length < 3 || hs < 0.5) return null;
      let mx = 0, my = 0; sp.forEach(([x, y]) => { mx += x; my += y; }); mx /= sp.length; my /= sp.length;
      let cxx = 0, cyy = 0, cxy = 0; sp.forEach(([x, y]) => { cxx += (x - mx) ** 2; cyy += (y - my) ** 2; cxy += (x - mx) * (y - my); });
      const th = 0.5 * Math.atan2(2 * cxy, cxx - cyy), nx = -Math.sin(th), ny = Math.cos(th);
      // 拟合出的"枝干"几乎和叶片平行：多半拿错了边（叶片贴着别的叶/侧枝），这时不按它截
      { const n0 = pts.length, i1 = Math.max(0, n0 - 1 - Math.round(r0 + 0.5 * ppm)), i0 = Math.max(0, i1 - Math.round(3 * ppm));
        if (i1 - i0 >= 3) { const u = dirAt(pts, i0, i1); if (Math.abs(u[0] * Math.cos(th) + u[1] * Math.sin(th)) > 0.9) return null; } }
      const dist = (p) => { const [x, y] = P(p); return Math.abs((x - mx) * nx + (y - my) * ny); };
      const n = pts.length;
      let i = n - 1, lim = Math.max(0, n - 1 - Math.round(hs + 4 * ppm));
      while (i > lim && dist(pts[i]) < hs) i--;
      if (i <= lim || i >= n - 1) return null;
      const d0 = dist(pts[i]), d1 = dist(pts[i + 1]);
      const f = d0 > d1 ? Math.max(0, Math.min(1, (d0 - hs) / (d0 - d1))) : 0;
      const a = P(pts[i]), b = P(pts[i + 1]);
      return { i, hs, pt: [a[0] + f * (b[0] - a[0]), a[1] + f * (b[1] - a[1])] };
    };

    const cands = [];
    const visitedEnd = new Set();
    for (const e0 of ends) {
      if (visitedEnd.has(e0.id)) continue;
      let node = e0.id, edge = g.edges[g.nodes[node].edges[0]];
      let pts = [];
      let junctions = 0, type = 'junction', cut = -1, endNode = -1, lastEdge = null, endJ = -1;
      const usedE = new Set();
      for (let guard = 0; guard < 40; guard++) {
        usedE.add(edge.id);
        const ep = edgePixels(g, edge, node);
        pts = pts.length ? pts.concat(ep.pts.slice(1)) : ep.pts;
        const other = ep.to;
        lastEdge = edge; endJ = other;
        if (deg[other] === 1) { type = 'end'; endNode = other; break; }
        const nk = findNeck(pts);
        if (nk >= 0) { type = 'neck'; cut = nk; break; }
        // 交叉点：找最顺的方向
        const n = pts.length, inD = dirAt(pts, Math.max(0, n - 1 - look), n - 1);
        const myW = medDT(pts.slice(Math.floor(n * 0.2), Math.max(Math.floor(n * 0.2) + 1, Math.floor(n * 0.8))));
        let best = null, bestA = Infinity;
        for (const ei of g.nodes[other].edges) {
          if (usedE.has(ei)) continue;
          const e2 = g.edges[ei];
          const p2 = edgePixels(g, e2, other).pts;
          const outD = dirAt(p2, 0, Math.min(p2.length - 1, look));
          const ang = Math.acos(Math.max(-1, Math.min(1, inD[0] * outD[0] + inD[1] * outD[1])));
          const wr = medDT(p2.slice(0, Math.min(p2.length, 3 * look))) / Math.max(0.5, myW);
          if (ang < bestA && wr > 0.6 && wr < 1.6) { bestA = ang; best = e2; }
        }
        if (best && bestA < 0.6) { junctions++; node = other; edge = best; continue; }
        type = 'junction'; break;
      }
      if (type === 'end') { visitedEnd.add(endNode); visitedEnd.add(e0.id); }
      let leafPts = pts, flags = [], cutPt = null, sf0 = null;
      if (type !== 'end') {
        // 在枝干表面截断：用交点附近枝干的中线和半宽，找叶中线离枝干中线 = 半宽 的位置
        const sf = stemSurfaceCut(pts, endJ, lastEdge);
        sf0 = sf;
        if (sf) { leafPts = pts.slice(0, sf.i + 1); cutPt = sf.pt; }
        else if (type === 'neck') leafPts = pts.slice(0, cut + 1);
        else {
          const n = pts.length, r = dt[pts[n - 1]];
          let s = 0, i = n - 1;
          while (i > 1 && s < r) { const a = P(pts[i]), b = P(pts[i - 1]); s += Math.hypot(a[0] - b[0], a[1] - b[1]); i--; }
          leafPts = pts.slice(0, i + 1);
        }
        if (type === 'junction' && !sf) flags.push('叶基和枝干分界不清');
      }
      if (junctions >= 2) continue; // 穿过多个分叉还在走：是枝干
      // 挂在枝上的"叶"，起点却是钝头：是枝干的剪口或顶芽，不是叶尖
      if (type !== 'end') {
        const body = pts.slice(Math.floor(pts.length * 0.2), Math.max(Math.floor(pts.length * 0.2) + 1, Math.floor(pts.length * 0.7)));
        if (dt[pts[0]] > 0.6 * medDT(body)) continue;
      }
      if (junctions === 1) flags.push('和别的叶片交叉');
      let len = 0; for (let i = 1; i < leafPts.length; i++) { const a = P(leafPts[i - 1]), b = P(leafPts[i]); len += Math.hypot(a[0] - b[0], a[1] - b[1]); }
      cands.push({ pts: leafPts, all: pts, type, len: len / ppm, flags, plateau: 2 * medDT(leafPts) / ppm, cutPt, hs: sf0 ? sf0.hs : null, turn: turning(leafPts.map(p => p % cw), leafPts.map(p => (p / cw) | 0)) });
    }
    const loops = Math.max(0, g.edges.length - g.nodes.length + 1);
    if (!cands.length) return { simple: false, leaves: [], stemOnly: true, loops };
    const medLen = quantile(cands.map(c => c.len), 0.5);
    const leaves = cands.filter(c => c.len >= Math.max(3, 0.3 * medLen) && !(c.type !== 'end' && c.len > 2.6 * medLen));
    const medPl = quantile(leaves.map(c => c.plateau), 0.5);
    leaves.forEach(c => { if (leaves.length >= 3 && (c.plateau > 1.5 * medPl || c.turn > 2.6)) { c.bad = true; c.flags = ['叶片互相压住，数值不可靠']; } });
    // 叶基处枝干半宽和同枝其它叶差别大：变粗多半是有叶片顺着枝干贴着/压着；变细多半是认错了枝干。叶基位置都可能不准
    const hsL = leaves.filter(c => c.hs != null && !c.bad).map(c => c.hs);
    if (hsL.length >= 3) {
      const medHs = quantile(hsL, 0.5);
      leaves.forEach(c => { if (!c.bad && c.hs != null && (c.hs > 1.35 * medHs || c.hs < 0.75 * medHs) && !c.flags.includes('叶基和枝干分界不清')) c.flags.push('叶基和枝干分界不清'); });
    }
    // 转为全分辨率坐标的种子
    const toFull = (p) => { const [cx, cy] = P(p); return [ox + (cx - 1) * q + ((q - 1) >> 1), oy + (cy - 1) * q + ((q - 1) >> 1)]; };
    const toFullXY = ([cx, cy]) => [ox + (cx - 1) * q + (q - 1) / 2, oy + (cy - 1) * q + (q - 1) / 2];
    const leafSeeds = leaves.map(c => { const a = c.pts.map(toFull); if (c.cutPt) a.push(toFullXY(c.cutPt)); return a; });
    const claimed = new Set(); leaves.forEach(c => c.pts.forEach(p => claimed.add(p)));
    const stemSeeds = [];
    for (let p = 0; p < cw * ch; p++) if (sk[p] && !claimed.has(p)) stemSeeds.push(toFull(p));
    return {
      simple: false,
      leaves: leaves.map((c, i) => ({ seeds: leafSeeds[i], base: c.type === 'end' ? null : leafSeeds[i][leafSeeds[i].length - 1], flags: c.flags, plateau: c.plateau, bad: !!c.bad })),
      stemSeeds, box: { ox, oy, bw, bh }, loops,
    };
  }

  // 按测地距离把一个连通域的像素分给各片叶子 / 枝干（多源最短路，3-4 权重）
  function assignRegions(lab, W, compId, box, seedLists, stemId) {
    const { ox, oy, bw, bh } = box;
    const n = bw * bh;
    const dist = new Int32Array(n).fill(0x3fffffff), owner = new Int32Array(n);
    const buckets = [];
    const push = (p, d) => { (buckets[d] || (buckets[d] = [])).push(p); };
    const seed = (x, y, o) => {
      x = Math.round(x); y = Math.round(y);
      if (x < ox || y < oy || x >= ox + bw || y >= oy + bh) return;
      const p = (y - oy) * bw + (x - ox);
      if (lab[y * W + x] !== compId) return;
      if (dist[p] === 0 && owner[p] !== stemId) return; // 已被叶片占用
      dist[p] = 0; owner[p] = o; push(p, 0);
    };
    seedLists.forEach(([list, o]) => list.forEach(([x, y]) => seed(x, y, o)));
    const NB = [[-1, 0, 3], [1, 0, 3], [0, -1, 3], [0, 1, 3], [-1, -1, 4], [1, -1, 4], [-1, 1, 4], [1, 1, 4]];
    for (let d = 0; d < buckets.length; d++) {
      const b = buckets[d]; if (!b) continue;
      for (let i = 0; i < b.length; i++) {
        const p = b[i]; if (dist[p] !== d) continue;
        const x = p % bw, y = (p / bw) | 0;
        for (const [dx, dy, c] of NB) {
          const xx = x + dx, yy = y + dy;
          if (xx < 0 || yy < 0 || xx >= bw || yy >= bh) continue;
          const qq = yy * bw + xx;
          if (lab[(yy + oy) * W + xx + ox] !== compId) continue;
          if (d + c < dist[qq]) { dist[qq] = d + c; owner[qq] = owner[p]; push(qq, d + c); }
        }
      }
      buckets[d] = null;
    }
    const boxes = new Map();
    for (let y = 0; y < bh; y++) for (let x = 0; x < bw; x++) {
      const p = y * bw + x, gp = (y + oy) * W + x + ox;
      if (lab[gp] !== compId) continue;
      if (dist[p] >= 0x3fffffff) { lab[gp] = stemId; continue; }
      const o = owner[p]; lab[gp] = o;
      if (o === stemId) continue;
      let b = boxes.get(o);
      if (!b) boxes.set(o, b = { minx: W, miny: Hh_MAX, maxx: -1, maxy: -1, area: 0 });
      const X = x + ox, Y = y + oy;
      if (X < b.minx) b.minx = X; if (X > b.maxx) b.maxx = X; if (Y < b.miny) b.miny = Y; if (Y > b.maxy) b.maxy = Y; b.area++;
    }
    return boxes;
  }
  const Hh_MAX = 1e9;

  /* ---------- 7. 由测量数据算长度/宽度（可反复调用：改切点、翻转、改校准） ---------- */
  function movAvg(a, half) {
    const n = a.length, out = new Float64Array(n);
    for (let k = 0; k < n; k++) {
      let s = 0, c = 0;
      for (let j = Math.max(0, k - half); j <= Math.min(n - 1, k + half); j++) { s += a[j]; c++; }
      out[k] = s / c;
    }
    return out;
  }
  function reverseLeaf(leaf) {
    const N = leaf.N, p = leaf.ptsNom, e = leaf.edgeNom;
    const np = new Float64Array(2 * N), ne = new Float64Array(4 * N);
    for (let k = 0; k < N; k++) {
      const j = N - 1 - k;
      np[2 * k] = p[2 * j]; np[2 * k + 1] = p[2 * j + 1];
      ne[4 * k] = e[4 * j + 2]; ne[4 * k + 1] = e[4 * j + 3]; ne[4 * k + 2] = e[4 * j]; ne[4 * k + 3] = e[4 * j + 1];
    }
    leaf.ptsNom = np; leaf.edgeNom = ne; leaf.reversed = !leaf.reversed;
    leaf.cutMode = 'auto';
  }
  function compute(leaf, opt) {
    const sx = opt.sx || 1, sy = opt.sy || 1, frac = opt.frac == null ? 0.3 : opt.frac;
    const N = leaf.N, p = leaf.ptsNom, e = leaf.edgeNom;
    const w = new Float64Array(N), arc = new Float64Array(N);
    for (let k = 0; k < N; k++) {
      w[k] = Math.hypot((e[4 * k] - e[4 * k + 2]) * sx, (e[4 * k + 1] - e[4 * k + 3]) * sy);
      if (k) arc[k] = arc[k - 1] + Math.hypot((p[2 * k] - p[2 * k - 2]) * sx, (p[2 * k + 1] - p[2 * k - 1]) * sy);
    }
    const wS = movAvg(w, 3), wC = movAvg(w, 2);
    let wmax = 0; for (let k = 0; k < N; k++) wmax = Math.max(wmax, wS[k]);
    // 自动叶柄切点：从叶柄端起，宽度第一次达到最大宽度 frac 处
    let auto = 0;
    for (let k = 0; frac > 0 && k < N; k++) {
      if (wC[k] >= frac * wmax) {
        auto = k === 0 ? 0 : k - 1 + (frac * wmax - wC[k - 1]) / Math.max(1e-9, wC[k] - wC[k - 1]);
        break;
      }
    }
    leaf.cutAuto = auto;
    if (leaf.cutMode === 'auto') leaf.cutIdx = auto;
    const c = Math.max(0, Math.min(N - 2, leaf.cutIdx));
    const k0 = Math.floor(c), f = c - k0;
    const cx = p[2 * k0] + f * (p[2 * k0 + 2] - p[2 * k0]), cy = p[2 * k0 + 1] + f * (p[2 * k0 + 3] - p[2 * k0 + 1]);
    const arcC = arc[k0] + f * (arc[k0 + 1] - arc[k0]);
    let maxIdx = Math.ceil(c), bw = 0;
    for (let k = Math.ceil(c); k < N; k++) if (wS[k] > bw) { bw = wS[k]; maxIdx = k; }
    leaf.curved = arc[N - 1] - arcC;
    leaf.straight = Math.hypot((p[2 * N - 2] - cx) * sx, (p[2 * N - 1] - cy) * sy);
    leaf.width = bw;
    leaf.maxIdx = maxIdx;
    leaf.wmaxAll = wmax;
    // 中部宽度：叶长一半处（±0.15mm 平均）
    const target = arcC + 0.5 * leaf.curved;
    let km = 0; while (km < N - 1 && arc[km + 1] < target) km++;
    const fm = km < N - 1 ? (target - arc[km]) / Math.max(1e-9, arc[km + 1] - arc[km]) : 0;
    leaf.midIdx = km + fm;
    leaf.widthMid = wS[km] + fm * ((km < N - 1 ? wS[km + 1] : wS[km]) - wS[km]);
    // 方向检查：叶柄端（起点）到 70% 宽度的距离应短于叶尖端
    let kb = 0; while (kb < N && wS[kb] < 0.7 * wmax) kb++;
    let kt = N - 1; while (kt > 0 && wS[kt] < 0.7 * wmax) kt--;
    leaf.dirSuspect = frac > 0 && (arc[kb] > 1.2 * (arc[N - 1] - arc[kt]) && arc[kb] > 1.5);
    return leaf;
  }

  /* ---------- 编号：从上到下分行，行内从左到右 ---------- */
  function readingOrder(leaves) {
    if (!leaves.length) return;
    const hs = leaves.map(l => l.bboxMM[3] - l.bboxMM[1]);
    const tol = Math.max(5, 0.5 * quantile(hs, 0.5));
    const arr = leaves.slice().sort((a, b) => a.cyMM - b.cyMM);
    const rows = [];
    for (const l of arr) {
      const r = rows[rows.length - 1];
      if (r && l.cyMM - r.y0 < tol) r.items.push(l); else rows.push({ y0: l.cyMM, items: [l] });
    }
    let no = 1;
    for (const r of rows) { r.items.sort((a, b) => a.cxMM - b.cxMM); for (const l of r.items) l.no = no++; }
  }

  /* ---------- 主流程 ---------- */
  async function process(img, opt, onStep) {
    opt = opt || {};
    const step = async (msg) => { if (onStep) { onStep(msg); await new Promise(r => setTimeout(r, 0)); } };
    const t0 = Date.now();
    const warnings = [];
    await step('寻找定位方块…');
    const det = detectMarkers(img);
    const board = det.board;
    const ref = refineMarkers(img, det.pts, board);
    const H = ref.H;
    ref.info.forEach((m, i) => {
      if (board.holes[i] ? m.holeVal < 0.35 : m.holeVal > 0.35)
        throw new Error('定位方块的白心和底板对不上（可能拍到了别的黑色东西）。请让四个角的黑方块完整进画面后重拍。');
      const exp = board.markerArea[i];
      if (m.area < exp * 0.8 || m.area > exp * 1.25)
        warnings.push(`第 ${i + 1} 个定位方块看起来不完整（被挡住或有反光），尺寸可能不准，建议重拍。`);
    });
    // 每毫米像素数
    const R = board.region;
    const cx = (R.x0 + R.x1) / 2, cy = (R.y0 + R.y1) / 2;
    const a = applyH(H, cx, cy), b = applyH(H, cx + 1, cy), c2 = applyH(H, cx, cy + 1);
    const native = Math.sqrt(Math.hypot(b[0] - a[0], b[1] - a[1]) * Math.hypot(c2[0] - a[0], c2[1] - a[1]));
    const areaMM = (R.x1 - R.x0) * (R.y1 - R.y0);
    const sCap = Math.sqrt((opt.maxPix || 12e6) / areaMM);
    const S = Math.max(8, Math.min(opt.maxS || 30, sCap, Math.max(10, native)));
    if (native < 12) warnings.push(`照片分辨率偏低（每毫米约 ${native.toFixed(1)} 像素），建议手机靠近一些或打开高像素模式。`);

    await step('拉正照片…');
    const rect = rectify(img, H, S, opt.dispS || 6, board);
    await step('识别叶片…');
    const { sc, W, Hh } = rect;
    // 阈值：纸张水平与叶片水平的中点
    const hist = new Uint32Array(256);
    for (let i = 0; i < sc.length; i++) hist[sc[i]]++;
    const histQ = (lo, q) => { let tot = 0; for (let v = lo; v < 256; v++) tot += hist[v]; let acc = 0; for (let v = lo; v < 256; v++) { acc += hist[v]; if (acc >= q * tot) return v; } return 255; };
    const paperLev = histQ(0, 0.5);
    const leafLev = histQ(70, 0.5);
    const T = Math.max(40, 0.5 * (paperLev + leafLev));
    const mask = new Uint8Array(W * Hh);
    for (let i = 0; i < sc.length; i++) mask[i] = sc[i] > T ? 1 : 0;
    const { labels, comps } = labelComponents(mask, W, Hh, true);
    const q = Math.max(1, Math.floor(S / 7));
    const ctx = { sc, lab: labels, W, Hh, S, q, paperLev, board, curl: !!opt.curl };
    if (globalThis.__dbg) globalThis.__ctx = ctx;
    const minArea = 3 * S * S;
    const leaves = [];

    if (board.grid) {
      /* 旧版底板：每格一片，按格子编号 */
      const g = board.grid;
      const cells = new Map();
      const areas = [];
      for (let k = 1; k < comps.length; k++) {
        const o = comps[k];
        if (o.area < minArea) continue;
        const xm = R.x0 + (o.cx + 0.5) / S, ym = R.y0 + (o.cy + 0.5) / S;
        const col = Math.floor((xm - g.x0) / g.cw), row = Math.floor((ym - g.y0) / g.rh);
        if (col < 0 || col >= g.cols || row < 0 || row >= g.rows) continue;
        const no = col * g.rows + row + 1;
        if (!cells.has(no)) cells.set(no, []);
        cells.get(no).push(o);
        areas.push(o.area);
      }
      const medArea = quantile(areas, 0.5);
      await step('测量中…');
      for (const [no, list] of cells) {
        list.sort((p, q) => q.area - p.area);
        const o = list[0];
        const leaf = measureLeaf(ctx, o.id, o, { orient: 'left' });
        leaf.no = no;
        const col = Math.floor((no - 1) / g.rows), row = (no - 1) % g.rows;
        const flags = [];
        if (list.length > 1) flags.push('格内有多个物体');
        const touches = o.minx === 0 || o.miny === 0 || o.maxx === W - 1 || o.maxy === Hh - 1;
        const [bx0, by0, bx1, by1] = leaf.bboxMM;
        const cellX0 = g.x0 + col * g.cw, cellY0 = g.y0 + row * g.rh;
        if (touches) flags.push('超出拍摄区域');
        else if (o.area > 2.2 * medArea || by0 < cellY0 - 3 || by1 > cellY0 + g.rh + 3 || bx1 > cellX0 + g.cw + 4) flags.push('可能和别的叶子粘连');
        if (leaf.shadow > 0.12) flags.push('边缘有阴影/可能翘起');
        leaf.flags = flags;
        compute(leaf, opt);
        if (leaf.dirSuspect) leaf.flags.push('叶柄方向可疑');
        leaves.push(leaf);
      }
      leaves.sort((p, q) => p.no - q.no);
    } else {
      /* 新版底板：自由摆放；相连的（枝条、挨在一起的叶子）自动拆开 */
      let nextId = comps.length + 1;
      const STEM = -1;
      const jobs = [];
      let stems = 0, overlaps = 0;
      for (let k = 1; k < comps.length; k++) {
        const o = comps[k];
        if (o.area < minArea) continue;
        const touches = o.minx === 0 || o.miny === 0 || o.maxx === W - 1 || o.maxy === Hh - 1;
        const an = analyzeComponent(ctx, o);
        if (an.simple) { jobs.push({ id: o.id, bb: o, flags: touches ? ['超出拍摄区域'] : [], orient: 'auto', src: 'single' }); continue; }
        overlaps += an.loops || 0;
        if (!an.leaves.length) { stems++; continue; }
        const lists = an.leaves.map(l => [l.seeds, nextId++]);
        lists.push([an.stemSeeds, STEM]);
        const boxes = assignRegions(labels, W, o.id, an.box, lists, STEM);
        an.leaves.forEach((l, i) => {
          const id = lists[i][1], bb = boxes.get(id);
          if (!bb || bb.area < 1.5 * S * S) return;
          const fl = l.flags.slice();
          const t2 = bb.minx === 0 || bb.miny === 0 || bb.maxx === W - 1 || bb.maxy === Hh - 1;
          if (t2) fl.push('超出拍摄区域');
          jobs.push({ id, bb, flags: fl, orient: l.base || 'auto', src: 'split', bad: l.bad });
        });
        stems++;
      }
      await step('测量中…');
      for (const j of jobs) {
        const leaf = measureLeaf(ctx, j.id, j.bb, { orient: j.orient });
        leaf.flags = j.flags;
        leaf.src = j.src;
        if (j.bad) { leaf.suspect = true; leaf.deleted = true; }
        if (leaf.shadow > 0.12) leaf.flags.push('边缘有阴影/可能翘起');
        compute(leaf, opt);
        if (leaf.dirSuspect && j.src === 'single') leaf.flags.push('叶柄方向可疑');
        leaves.push(leaf);
      }
      readingOrder(leaves);
      leaves.sort((p, q) => p.no - q.no);
      const ws = leaves.filter(l => !l.suspect).map(l => l.width), mW = quantile(ws, 0.5);
      leaves.forEach(l => {
        if (l.suspect || leaves.length < 3) return;
        if (l.src === 'split' && l.width > 1.6 * mW) { l.suspect = true; l.deleted = true; l.flags = ['叶片互相压住，数值不可靠']; }
        else if (l.width > 1.7 * mW) l.flags.push('可能是两片叶子并在一起');
      });
      if (stems) warnings.push(`有 ${stems} 处相连的叶片/枝条已自动拆开，枝干部分不计入。请逐片核对编号。`);
      const nBad = leaves.filter(l => l.suspect).length;
      if (overlaps || nBad) warnings.push(`发现约 ${Math.max(overlaps, nBad)} 处叶片互相压在一起，这些叶片没测或已自动排除（灰色）。要测它们，请把叶片拨开不重叠后重拍。`);
    }
    // 中线没跟住叶形（uncov 正常叶为 0；S 形被拉直量时 ≥1%）
    leaves.forEach(l => {
      if (l.deleted) return;
      if (!opt.curl && (l.turnAbs > 2.6 || l.uncov > 0.005)) l.flags.push('弯得很厉害，建议打开卷曲模式重测');
      else if (opt.curl && l.uncov > 0.005) l.flags.push('中线可能没跟住叶形，请放大检查');
      if (l.touch && !l.flags.some(f => f.includes('交叉') || f.includes('压住'))) l.flags.push('叶端挨着别的叶片，长度可能不准');
    });
    // 长度异常
    const lens = leaves.map(l => l.curved);
    const mL = quantile(lens, 0.5);
    if (leaves.length >= 3) leaves.forEach(l => { if (l.curved < 0.6 * mL || l.curved > 1.5 * mL) l.flags.push('长度和同组差别大'); });
    const blurs = leaves.map(l => l.blur).filter(v => v != null);
    const blur = blurs.length ? quantile(blurs, 0.5) : null;
    if (blur != null && blur > 0.13) warnings.push(`照片偏模糊（边缘过渡约 ${blur.toFixed(2)} mm），建议对好焦、拿稳后重拍。`);
    return {
      H, S, native, leaves, warnings, blur, disp: rect.disp, ms: Date.now() - t0, markers: ref.pts,
      board: { id: board.id, name: board.name, region: board.region },
    };
  }

  // 从原图按底板坐标渲染一块区域（用于放大查看单片叶子）
  function renderRegion(img, H, x0, y0, x1, y1, S) {
    const W = Math.max(1, Math.round((x1 - x0) * S)), Hh = Math.max(1, Math.round((y1 - y0) * S));
    const out = new Uint8ClampedArray(W * Hh * 4), rgb = new Float64Array(3);
    for (let j = 0; j < Hh; j++) for (let i = 0; i < W; i++) {
      const [X, Y] = applyH(H, x0 + (i + 0.5) / S, y0 + (j + 0.5) / S);
      sampleRGB(img, X, Y, rgb);
      const p = (j * W + i) * 4;
      out[p] = rgb[0]; out[p + 1] = rgb[1]; out[p + 2] = rgb[2]; out[p + 3] = 255;
    }
    return { data: out, width: W, height: Hh };
  }

  root.LeafMeasure = { BOARD, BOARDS, process, compute, reverseLeaf, renderRegion, homography, applyH, _internal: { thin, buildGraph, chamferDT } };
})(typeof window !== 'undefined' ? window : globalThis);
