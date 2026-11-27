# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Completely independent naive reference oracle for Pillars I-V.

Deliberately avoids every optimization and shared helper from `src/schur_clifford/engine.py`:
- Uses polynomial-ring representations for GF(8) and GF(9) (tuples of bit/trit coefficients)
- Uses naive row-echelon rank computation over polynomial tuples
- Evaluates AGL(4,2) directly on 16-entry truth tables and explicit Mobius sums
- Enumerates E6 subspaces directly over 6-bit tuples without bitmask matrix shortcuts
"""

from __future__ import annotations

import hashlib
import itertools
import json
from typing import Any

# ---------------------------------------------------------------------------
# Independent Polynomial-Tuple Arithmetic for GF(p), GF(8), GF(9)
# ---------------------------------------------------------------------------


def gf8_from_int(n: int) -> tuple[int, int, int]:
    return (n & 1, (n >> 1) & 1, (n >> 2) & 1)


def gf8_add(a: tuple[int, int, int], b: tuple[int, int, int]) -> tuple[int, int, int]:
    return (a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2])


def gf8_mul(a: tuple[int, int, int], b: tuple[int, int, int]) -> tuple[int, int, int]:
    # Polynomial product mod (x^3 + x + 1) over F_2
    p = [0] * 5
    for i in range(3):
        for j in range(3):
            p[i + j] ^= a[i] & b[j]
    # Reduce x^4 = x^2 + x, x^3 = x + 1
    if p[4]:
        p[2] ^= 1
        p[1] ^= 1
    if p[3]:
        p[1] ^= 1
        p[0] ^= 1
    return (p[0], p[1], p[2])


def gf8_inv(a: tuple[int, int, int]) -> tuple[int, int, int]:
    for n in range(1, 8):
        b = gf8_from_int(n)
        if gf8_mul(a, b) == (1, 0, 0):
            return b
    raise ZeroDivisionError("Zero has no inverse in GF(8)")


def gf9_from_int(n: int) -> tuple[int, int]:
    return (n % 3, n // 3)


def gf9_add(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return ((a[0] + b[0]) % 3, (a[1] + b[1]) % 3)


def gf9_sub(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return ((a[0] - b[0]) % 3, (a[1] - b[1]) % 3)


def gf9_mul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    # (a0 + a1 i)(b0 + b1 i) mod (i^2 + 1) = (a0 b0 - a1 b1) + (a0 b1 + a1 b0) i
    return ((a[0] * b[0] - a[1] * b[1]) % 3, (a[0] * b[1] + a[1] * b[0]) % 3)


def gf9_inv(a: tuple[int, int]) -> tuple[int, int]:
    for n in range(1, 9):
        b = gf9_from_int(n)
        if gf9_mul(a, b) == (1, 0):
            return b
    raise ZeroDivisionError("Zero has no inverse in GF(9)")


def naive_rank(rows: list[list[Any]], zero: Any, sub_fn: Any, mul_fn: Any, inv_fn: Any) -> int:
    if not rows:
        return 0
    m = [r[:] for r in rows]
    nr, nc = len(m), len(m[0])
    r = 0
    for c in range(nc):
        piv = next((i for i in range(r, nr) if m[i][c] != zero), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        inv = inv_fn(m[r][c])
        m[r] = [mul_fn(x, inv) for x in m[r]]
        for i in range(nr):
            if i != r and m[i][c] != zero:
                fac = m[i][c]
                m[i] = [sub_fn(m[i][j], mul_fn(fac, m[r][j])) for j in range(nc)]
        r += 1
        if r == nr:
            break
    return r


def naive_nullspace_modp(mat: list[list[int]], p: int) -> list[list[int]]:
    m = [[x % p for x in row] for row in mat]
    nr, nc = len(m), len(m[0])
    pivs: list[int] = []
    r = 0
    for c in range(nc):
        piv = next((i for i in range(r, nr) if m[i][c] != 0), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        inv = pow(m[r][c], p - 2, p)
        m[r] = [(x * inv) % p for x in m[r]]
        for i in range(nr):
            if i != r and m[i][c] != 0:
                fac = m[i][c]
                m[i] = [(m[i][j] - fac * m[r][j]) % p for j in range(nc)]
        pivs.append(c)
        r += 1
    free = [c for c in range(nc) if c not in pivs]
    ns: list[list[int]] = []
    for fc in free:
        v = [0] * nc
        v[fc] = 1
        for row_idx, pc in enumerate(pivs):
            v[pc] = (-m[row_idx][fc]) % p
        ns.append(v)
    return ns


def oracle_verify_all() -> dict[str, Any]:
    # --- Pillar I ---
    def rmod5(rows: list[list[int]]) -> int:
        return naive_rank(
            rows,
            0,
            lambda a, b: (a - b) % 5,
            lambda a, b: (a * b) % 5,
            lambda a: pow(a, 3, 5),
        )

    h_rep3 = [[1, 4, 0], [0, 1, 4]]
    hz13 = [[0] * 13 for _ in range(6)]
    for i in range(3):
        for r in range(2):
            for c in range(3):
                hz13[i * 2 + r][i * 3 + c] = h_rep3[r][c]
            for c in range(2):
                hz13[i * 2 + r][9 + c * 2 + r] = (-h_rep3[c][i]) % 5
    d13 = naive_nullspace_modp(hz13, 5)
    hgp13_rank = rmod5([[(u[k] * v[k]) % 5 for k in range(13)] for u in d13 for v in d13])

    def circ5(L: int, pairs: list[tuple[int, int]]) -> list[list[int]]:
        mat = [[0] * L for _ in range(L)]
        for sh, cf in pairs:
            for i in range(L):
                mat[i][(i + sh) % L] = (mat[i][(i + sh) % L] + cf) % 5
        return mat

    a0, a1 = circ5(3, [(0, 1), (1, 1)]), circ5(3, [(0, 1), (1, 2)])
    b0, b1 = circ5(3, [(0, 1), (1, 1)]), circ5(3, [(0, 1), (2, 1)])
    hz15 = [
        b0[i] + b1[i] + [0] * 6 + [(-a0[j][i]) % 5 for j in range(3)] for i in range(3)
    ] + [
        [0] * 6 + b0[i] + b1[i] + [(-a1[j][i]) % 5 for j in range(3)] for i in range(3)
    ]
    d15 = naive_nullspace_modp(hz15, 5)
    lp15_rank = rmod5([[(u[k] * v[k]) % 5 for k in range(15)] for u in d15 for v in d15])

    id2 = circ5(2, [(0, 1)])
    p1 = circ5(2, [(0, 1), (1, 1)])
    p2 = circ5(2, [(0, 1), (1, 2)])
    z2 = [[0, 0], [0, 0]]
    blk = [[id2, p1, z2], [z2, id2, p2]]
    hz26: list[list[int]] = []
    for ro in range(3):
        for ri in range(2):
            for sr in range(2):
                row: list[int] = []
                for co in range(3):
                    for ci in range(3):
                        row.extend((blk[ri][ci] if ro == co else z2)[sr])
                for co in range(2):
                    for ci in range(2):
                        if ri == ci:
                            t = blk[co][ro]
                            row.extend([(-t[j][sr]) % 5 for j in range(2)])
                        else:
                            row.extend([0, 0])
                hz26.append(row)
    d26 = naive_nullspace_modp(hz26, 5)
    lp26_rank = rmod5([[(u[k] * v[k]) % 5 for k in range(26)] for u in d26 for v in d26])

    bb_a = circ5(6, [(0, 1), (1, 1), (2, 2)])
    bb_b = circ5(6, [(0, 1), (1, 1), (3, 3)])
    hz12 = [bb_b[i] + [(-bb_a[j][i]) % 5 for j in range(6)] for i in range(6)]
    d12 = naive_nullspace_modp(hz12, 5)
    bb12_rank = rmod5([[(u[k] * v[k]) % 5 for k in range(12)] for u in d12 for v in d12])

    # --- Pillar II ---
    d4 = [[1, 1, 0, 0], [0, 0, 1, 1]]
    a3_4 = naive_nullspace_modp(
        [[(1 * u[i] * v[i]) % 5 for i in range(4)] for u in d4 for v in d4], 5
    )
    dim_q3_4 = rmod5([[sum(a[i] * pow(d4[0][i], 3, 5) for i in range(4)) % 5] for a in a3_4])

    cx10 = [[pow(x, deg, 11) for x in range(1, 11)] for deg in range(2)]
    d10 = [[pow(x, deg, 11) for x in range(1, 11)] for deg in range(3)]
    a3_10 = naive_nullspace_modp(
        [[(c[i] * u[i] * v[i]) % 11 for i in range(10)] for c in cx10 for u in d10 for v in d10], 11
    )
    dim_q3_10 = naive_rank(
        [[sum(a[i] * pow(d10[2][i], 3, 11) for i in range(10)) % 11] for a in a3_10],
        0,
        lambda a, b: (a - b) % 11,
        lambda a, b: (a * b) % 11,
        lambda a: pow(a, 9, 11),
    )

    # --- Pillar III ---
    f8_raw = [
        [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
        [3, 1, 1, 2, 0, 3, 1, 1, 4, 0, 4, 2],
        [6, 7, 1, 2, 4, 3, 6, 1, 5, 0, 6, 1],
        [3, 6, 4, 0, 4, 4, 1, 3, 4, 0, 1, 6],
        [2, 4, 6, 3, 7, 0, 4, 4, 0, 5, 0, 1],
    ]
    f8_poly = [[gf8_from_int(x) for x in row] for row in f8_raw]
    f8_frob = [[gf8_mul(x, x) for x in row] for row in f8_poly]
    f8_class = naive_rank(
        [[gf8_mul(u[i], v[i]) for i in range(12)] for u in f8_poly for v in f8_poly],
        (0, 0, 0),
        gf8_add,
        gf8_mul,
        gf8_inv,
    )
    f8_frob_r = naive_rank(
        [[gf8_mul(u[i], v[i]) for i in range(12)] for u in f8_poly for v in f8_frob],
        (0, 0, 0),
        gf8_add,
        gf8_mul,
        gf8_inv,
    )

    # Exhaustive 8^5 * 8 = 262,144 check using polynomial-tuple arithmetic
    elems8 = [gf8_from_int(i) for i in range(8)]

    def gf8_pow7(x: tuple[int, int, int]) -> tuple[int, int, int]:
        x2 = gf8_mul(x, x)
        x3 = gf8_mul(x, x2)
        x4 = gf8_mul(x2, x2)
        return gf8_mul(x3, x4)

    # Generate all 32768 codewords directly via Cartesian product
    checked = 0
    violations = 0
    # Pre-scale each basis row by each scalar 0..7
    scaled = [[[gf8_mul(s, x) for x in row] for s in elems8] for row in f8_poly]
    for c0, c1, c2, c3, c4 in itertools.product(range(8), repeat=5):
        cw = [
            gf8_add(
                gf8_add(gf8_add(scaled[0][c0][i], scaled[1][c1][i]), gf8_add(scaled[2][c2][i], scaled[3][c3][i])),
                scaled[4][c4][i],
            )
            for i in range(12)
        ]
        fr = (0, 0, 0)
        for x in cw:
            fr = gf8_add(fr, gf8_pow7(x))
        for lam in elems8:
            frc = (0, 0, 0)
            for x in cw:
                frc = gf8_add(frc, gf8_pow7(gf8_add(x, lam)))
            if frc != fr:
                violations += 1
            checked += 1

    # diff3 witness
    u8, w8 = f8_poly[1], f8_poly[2]
    v8 = [gf8_mul((0, 1, 0), x) for x in f8_poly[1]]
    d3_8 = (0, 0, 0)
    for bits in itertools.product((0, 1), repeat=3):
        acc = (0, 0, 0)
        for i in range(12):
            xi = (0, 0, 0)
            if bits[0]:
                xi = gf8_add(xi, u8[i])
            if bits[1]:
                xi = gf8_add(xi, v8[i])
            if bits[2]:
                xi = gf8_add(xi, w8[i])
            acc = gf8_add(acc, gf8_pow7(xi))
        d3_8 = gf8_add(d3_8, acc)

    # GF(8) cyc7
    pows_a = [(1, 0, 0)]
    for _ in range(6):
        pows_a.append(gf8_mul(pows_a[-1], (0, 1, 0)))
    cyc7 = [[pows_a[(k * j) % 7] for j in range(7)] for k in range(3)]
    cyc7_f = [[gf8_mul(x, x) for x in row] for row in cyc7]
    f8_cyc7_c = naive_rank(
        [[gf8_mul(u[i], v[i]) for i in range(7)] for u in cyc7 for v in cyc7],
        (0, 0, 0),
        gf8_add,
        gf8_mul,
        gf8_inv,
    )
    f8_cyc7_f = naive_rank(
        [[gf8_mul(u[i], v[i]) for i in range(7)] for u in cyc7 for v in cyc7_f],
        (0, 0, 0),
        gf8_add,
        gf8_mul,
        gf8_inv,
    )

    # GF(9) D6 & cyc8
    f9_d6_raw = [[1, 0, 0, 1, 4, 7], [0, 1, 0, 7, 8, 1], [0, 0, 1, 5, 6, 7]]
    f9_d6 = [[gf9_from_int(x) for x in row] for row in f9_d6_raw]
    f9_d6_f = [[gf9_mul(x, gf9_mul(x, x)) for x in row] for row in f9_d6]
    f9_d6_c = naive_rank(
        [[gf9_mul(u[i], v[i]) for i in range(6)] for u in f9_d6 for v in f9_d6],
        (0, 0),
        gf9_sub,
        gf9_mul,
        gf9_inv,
    )
    f9_d6_fr = naive_rank(
        [[gf9_mul(u[i], v[i]) for i in range(6)] for u in f9_d6 for v in f9_d6_f],
        (0, 0),
        gf9_sub,
        gf9_mul,
        gf9_inv,
    )

    pows_g = [(1, 0)]
    for _ in range(7):
        pows_g.append(gf9_mul(pows_g[-1], (1, 1)))
    cyc8 = [[pows_g[(k * j) % 8] for j in range(8)] for k in range(3)]
    cyc8_f = [[gf9_mul(x, gf9_mul(x, x)) for x in row] for row in cyc8]
    f9_cyc8_c = naive_rank(
        [[gf9_mul(u[i], v[i]) for i in range(8)] for u in cyc8 for v in cyc8],
        (0, 0),
        gf9_sub,
        gf9_mul,
        gf9_inv,
    )
    f9_cyc8_fr = naive_rank(
        [[gf9_mul(u[i], v[i]) for i in range(8)] for u in cyc8 for v in cyc8_f],
        (0, 0),
        gf9_sub,
        gf9_mul,
        gf9_inv,
    )

    # --- Pillar IV ---
    a_vecs = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)]
    neg_a = {((-a[0]) % 4, (-a[1]) % 4, (-a[2]) % 4) for a in a_vecs}
    a_set = set(a_vecs)
    all_g = list(itertools.product(range(4), repeat=3))
    chars = {
        gam: [pow(2, (gam[0] * g[0] + gam[1] * g[1] + gam[2] * g[2]) % 4, 5) for g in all_g]
        for gam in all_g
    }
    log_modes = [g for g in all_g if g not in a_set and g not in neg_a]
    esc_cnt = 0
    chi0 = chars[(0, 0, 0)]
    for gam in log_modes:
        ng = ((-gam[0]) % 4, (-gam[1]) % 4, (-gam[2]) % 4)
        c_ng = chars[ng]
        c_g = chars[gam]
        if not all(sum(c_ng[i] * chars[a][i] for i in range(64)) % 5 == 0 for a in a_vecs):
            continue
        if sum(c_ng[i] * c_g[i] for i in range(64)) % 5 != 4:
            continue
        if any(sum(c_ng[i] * chars[d][i] for i in range(64)) % 5 != 0 for d in all_g if d != gam):
            continue
        # Direct 8-point diff3 evaluation of Q_unif(x) * <c_ng, x> at u=v=chi0, w=c_g
        def eval_esc(x: list[int], coeff: list[int] = c_ng) -> int:
            q = sum(v * v for v in x) % 5
            lin = sum(coeff[i] * x[i] for i in range(64)) % 5
            return (q * lin) % 5

        d3_esc = 0
        for bit0, bit1, bit2 in itertools.product((0, 1), repeat=3):
            xv = [(bit0 * chi0[i] + bit1 * chi0[i] + bit2 * c_g[i]) % 5 for i in range(64)]
            sign = 1 if (bit0 + bit1 + bit2) % 2 == 1 else -1
            d3_esc = (d3_esc + sign * eval_esc(xv)) % 5
        if d3_esc != 0:
            esc_cnt += 1

    # Direct 16-point diff4 evaluation of Q_unif(x)^2 at u=v=w=z=chi0
    d4_val = 0
    for bits in itertools.product((0, 1), repeat=4):
        mult = sum(bits)
        xv4 = [(mult * chi0[i]) % 5 for i in range(64)]
        q = sum(v * v for v in xv4) % 5
        sign = 1 if mult % 2 == 0 else -1
        d4_val = (d4_val + sign * q * q) % 5

    prod_1loc = [
        [(chars[a][i] * chars[g][i]) % 5 for i in range(64)]
        for a in a_vecs
        for g in all_g
        if g not in neg_a
    ]
    q1_dim = 64 - rmod5(prod_1loc)

    hgp_b = [
        [1, 0, 0, 4, 0, 0, 0, 0, 0, 1, 0, 0, 0],
        [0, 1, 0, 0, 4, 0, 0, 0, 0, 4, 1, 0, 0],
        [0, 0, 1, 0, 0, 4, 0, 0, 0, 0, 4, 0, 0],
        [0, 0, 0, 1, 0, 0, 4, 0, 0, 0, 0, 1, 0],
        [0, 0, 0, 0, 1, 0, 0, 4, 0, 0, 0, 4, 1],
        [0, 0, 0, 0, 0, 1, 0, 0, 4, 0, 0, 0, 4],
        [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ]

    def tau(u: list[int], v: list[int], w: list[int]) -> list[int]:
        res = [(u[i] * v[i] * w[i]) % 5 for i in range(13)]
        for i in range(13):
            for j in range(13):
                if i != j:
                    res.append((2 * (u[i] * v[i] * w[j] + u[i] * w[i] * v[j] + v[i] * w[i] * u[j])) % 5)
        return res

    rows_cx = [tau(hgp_b[p], hgp_b[q], hgp_b[r]) for p in range(6) for q in range(7) for r in range(q, 7)]
    hgp_qdim = rmod5(rows_cx + [tau(hgp_b[6], hgp_b[6], hgp_b[6])]) - rmod5(rows_cx)

    # --- Pillar V ---
    monos = (3, 5, 6, 9, 10, 12, 7, 11, 13, 14, 15)
    gens = (
        ((2, 1, 4, 8), 0),
        ((2, 4, 8, 1), 0),
        ((3, 2, 4, 8), 0),
        ((1, 2, 4, 8), 1),
        ((8, 1, 2, 4), 0),
    )

    def d4b(a: int, b: int) -> int:
        return bin(a & b).count("1") & 1

    # Build explicit action tables directly via truth tables and Mobius sums
    def act_q_naive(rows: tuple[int, int, int, int], b: int, q: int) -> int:
        f = [0] * 16
        for x in range(16):
            y = (d4b(rows[0], x) | (d4b(rows[1], x) << 1) | (d4b(rows[2], x) << 2) | (d4b(rows[3], x) << 3)) ^ b
            val = 0
            for k, m in enumerate(monos):
                if ((q >> k) & 1) and ((y & m) == m):
                    val ^= 1
            f[x] = val
        out = 0
        for k, m in enumerate(monos):
            c = 0
            for x in range(16):
                if (x & m) == x:
                    c ^= f[x]
            if c:
                out |= 1 << k
        return out

    # Precompute action on basis bits -> exact linear verification on all 2048
    g_q_action = [[act_q_naive(rows, b, 1 << k) for k in range(11)] for rows, b in gens]

    def apply_g_q(gi: int, q: int) -> int:
        out = 0
        cols = g_q_action[gi]
        for k in range(11):
            if (q >> k) & 1:
                out ^= cols[k]
        return out

    def apply_g_p(gi: int, p: int) -> int:
        rows = gens[gi][0]
        out = 0
        for j in range(4):
            bit = sum(((rows[i] >> j) & 1) & ((p >> i) & 1) for i in range(4)) & 1
            out |= bit << j
        return out

    # Connected components of q
    seen_q = [False] * 2048
    q_orbs = 0
    for q0 in range(2048):
        if seen_q[q0]:
            continue
        q_orbs += 1
        stack = [q0]
        seen_q[q0] = True
        while stack:
            cur = stack.pop()
            for gi in range(5):
                nxt = apply_g_q(gi, cur)
                if not seen_q[nxt]:
                    seen_q[nxt] = True
                    stack.append(nxt)

    # Connected components of (p, q)
    seen_pq = [False] * 32768
    pq_orbs = 0
    pq_sum = 0
    reps: list[tuple[int, int]] = []
    for idx in range(32768):
        if seen_pq[idx]:
            continue
        pq_orbs += 1
        reps.append((idx >> 11, idx & 2047))
        stack = [idx]
        seen_pq[idx] = True
        while stack:
            cur = stack.pop()
            pq_sum += 1
            cp, cq = cur >> 11, cur & 2047
            for gi in range(5):
                nidx = (apply_g_p(gi, cp) << 11) | apply_g_q(gi, cq)
                if not seen_pq[nidx]:
                    seen_pq[nidx] = True
                    stack.append(nidx)

    # Quartic rank 14 check via naive F_2 Gaussian elimination
    q_full14 = 0
    for p, q in reps:
        if q < 1024:
            continue
        f_q = [sum(((q >> k) & 1) & (1 if (x & m) == m else 0) for k, m in enumerate(monos)) & 1 for x in range(16)]
        mat_f2: list[list[int]] = []
        for a in range(1, 16):
            pa = d4b(p, a)
            e0 = f_q[a] ^ f_q[0]
            row = [(f_q[x ^ a] ^ f_q[x] ^ (pa & d4b(p, x)) ^ e0) for x in range(1, 16)]
            mat_f2.append(row)
        rk = naive_rank(mat_f2, 0, lambda x, y: x ^ y, lambda x, y: x & y, lambda x: x)
        if rk == 14:
            q_full14 += 1

    # E6 Sp(6, F2) via 6x6 0/1 matrices
    def cols_to_mat(cols: list[int]) -> list[list[int]]:
        return [[(cols[c] >> r) & 1 for c in range(6)] for r in range(6)]

    def mm(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
        return [[sum(a[i][k] & b[k][j] for k in range(6)) & 1 for j in range(6)] for i in range(6)]

    def mv(a: list[list[int]], v: tuple[int, ...]) -> tuple[int, ...]:
        return tuple(sum(a[i][k] & v[k] for k in range(6)) & 1 for i in range(6))

    def order(a: list[list[int]]) -> int:
        ident = [[1 if i == j else 0 for j in range(6)] for i in range(6)]
        cur = a
        for k in range(1, 100):
            if cur == ident:
                return k
            cur = mm(cur, a)
        raise RuntimeError("order overflow")

    ma = cols_to_mat([6, 3, 61, 36, 10, 63])
    mb = cols_to_mat([34, 22, 8, 4, 2, 1])
    mm_e6 = mm(ma, mm(mb, mb))

    vecs6 = list(itertools.product((0, 1), repeat=6))
    nz6 = vecs6[1:]

    def symp(u: tuple[int, ...], v: tuple[int, ...]) -> int:
        return (u[0] & v[3]) ^ (u[3] & v[0]) ^ (u[1] & v[4]) ^ (u[4] & v[1]) ^ (u[2] & v[5]) ^ (u[5] & v[2])

    def vxor(u: tuple[int, ...], v: tuple[int, ...]) -> tuple[int, ...]:
        return tuple(a ^ b for a, b in zip(u, v, strict=False))

    lags: set[frozenset[tuple[int, ...]]] = set()
    for i1, v1 in enumerate(nz6):
        for i2 in range(i1 + 1, len(nz6)):
            v2 = nz6[i2]
            if symp(v1, v2) != 0:
                continue
            s12 = {vecs6[0], v1, v2, vxor(v1, v2)}
            for i3 in range(i2 + 1, len(nz6)):
                v3 = nz6[i3]
                if v3 in s12 or symp(v1, v3) != 0 or symp(v2, v3) != 0:
                    continue
                lags.add(frozenset(vxor(x, y) for x in s12 for y in (vecs6[0], v3)))

    inv_lags = sum(
        1 for lag in lags if all(mv(ma, x) in lag and mv(mb, x) in lag for x in lag)
    )

    return {
        "pillar1_hgp": {
            "bb_1x1_n12_schur_rank": bb12_rank,
            "hgp_rep3_13_1_3_dim_d": len(d13),
            "hgp_rep3_13_1_3_saturated": hgp13_rank == 13,
            "hgp_rep3_13_1_3_schur_rank": hgp13_rank,
            "lp_1x2_n15_schur_rank": lp15_rank,
            "lp_2x3_n26_schur_rank": lp26_rank,
        },
        "pillar2_defect": {
            "rs_10_1_3_gf11_dim_q3": dim_q3_10,
            "rs_10_1_3_gf11_kappa3": len(a3_10),
            "trivial_4_1_2_gf5_dim_q3": dim_q3_4,
            "trivial_4_1_2_gf5_kappa3": len(a3_4),
        },
        "pillar3_prime_power": {
            "gf8_12_4_2_classical_rank": f8_class,
            "gf8_12_4_2_css_transitions_checked": checked,
            "gf8_12_4_2_css_violations": violations,
            "gf8_12_4_2_diff3_nonzero": d3_8 != (0, 0, 0),
            "gf8_12_4_2_frob2_rank": f8_frob_r,
            "gf8_cyc7_classical_rank": f8_cyc7_c,
            "gf8_cyc7_frob2_rank": f8_cyc7_f,
            "gf9_cyc8_classical_rank": f9_cyc8_c,
            "gf9_cyc8_frob3_rank": f9_cyc8_fr,
            "gf9_d6_classical_rank": f9_d6_c,
            "gf9_d6_frob3_rank": f9_d6_fr,
        },
        "pillar4_two_local": {
            "hgp13_2local_cubic_quotient_dim": hgp_qdim,
            "q3_star_1local_quad_dim": q1_dim,
            "q3_star_level4_diff4_nonzero": d4_val != 0,
            "q3_star_logical_modes": len(log_modes),
            "q3_star_modes_escaping_2local": esc_cnt,
        },
        "pillar5_galois": {
            "agl42_orbit_count": pq_orbs,
            "agl42_orbit_size_sum": pq_sum,
            "agl42_q_orbit_count": q_orbs,
            "agl42_quartic_full_rank14_count": q_full14,
            "e6_a_order": order(ma),
            "e6_b_order": order(mb),
            "e6_invariant_lagrangians": inv_lags,
            "e6_m_order": order(mm_e6),
            "e6_total_lagrangians": len(lags),
        },
    }


def oracle_canonical_json() -> str:
    return json.dumps(oracle_verify_all(), sort_keys=True, separators=(",", ":"))


def oracle_canonical_digest() -> str:
    return hashlib.sha256(oracle_canonical_json().encode("utf-8")).hexdigest()


if __name__ == "__main__":
    print(oracle_canonical_json())
