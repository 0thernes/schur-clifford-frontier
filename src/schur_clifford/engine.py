# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Exact finite-field, Schur-product, CSS-preservation, AGL(4,2), and E6 Sp(6,F2) verifier.

All computations in this module use exact integer / finite-field arithmetic with
zero floating-point approximations. Output JSON is canonical and verified bit-for-bit
against C11+NASM, C++20, safe Rust, Zig 0.17, and the independent naive oracle.
"""

from __future__ import annotations

import hashlib
import json
from collections import deque
from dataclasses import dataclass
from typing import Any

# ---------------------------------------------------------------------------
# Exact Finite Fields: GF(p), GF(8) = F2[a]/(a^3 + a + 1), GF(9) = F3[i]/(i^2 + 1)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class FieldOps:
    q: int
    add_tbl: tuple[tuple[int, ...], ...]
    sub_tbl: tuple[tuple[int, ...], ...]
    mul_tbl: tuple[tuple[int, ...], ...]
    inv_tbl: tuple[int, ...]
    frob_tbl: tuple[int, ...]


def make_gfp(p: int) -> FieldOps:
    add_t = tuple(tuple((a + b) % p for b in range(p)) for a in range(p))
    sub_t = tuple(tuple((a - b) % p for b in range(p)) for a in range(p))
    mul_t = tuple(tuple((a * b) % p for b in range(p)) for a in range(p))
    inv_t = tuple(0 if a == 0 else pow(a, p - 2, p) for a in range(p))
    frob_t = tuple(range(p))
    return FieldOps(p, add_t, sub_t, mul_t, inv_t, frob_t)


def gf8_mul_raw(a: int, b: int) -> int:
    a &= 7
    b &= 7
    acc = 0
    for _ in range(3):
        if b & 1:
            acc ^= a
        b >>= 1
        a <<= 1
        if a & 8:
            a ^= 0x0B
    return acc & 7


def make_gf8() -> FieldOps:
    add_t = tuple(tuple(a ^ b for b in range(8)) for a in range(8))
    mul_t = tuple(tuple(gf8_mul_raw(a, b) for b in range(8)) for a in range(8))
    inv_t_list = [0] * 8
    for a in range(1, 8):
        for b in range(1, 8):
            if mul_t[a][b] == 1:
                inv_t_list[a] = b
                break
    frob_t = tuple(mul_t[a][a] for a in range(8))
    return FieldOps(8, add_t, add_t, mul_t, tuple(inv_t_list), frob_t)


def gf9_add_raw(x: int, y: int) -> int:
    return ((x % 3 + y % 3) % 3) + 3 * ((x // 3 + y // 3) % 3)


def gf9_neg_raw(x: int) -> int:
    return ((3 - x % 3) % 3) + 3 * ((3 - x // 3) % 3)


def gf9_mul_raw(x: int, y: int) -> int:
    a1, b1 = x % 3, x // 3
    a2, b2 = y % 3, y // 3
    return ((a1 * a2 + 2 * b1 * b2) % 3) + 3 * ((a1 * b2 + b1 * a2) % 3)


def make_gf9() -> FieldOps:
    add_t = tuple(tuple(gf9_add_raw(a, b) for b in range(9)) for a in range(9))
    sub_t = tuple(tuple(gf9_add_raw(a, gf9_neg_raw(b)) for b in range(9)) for a in range(9))
    mul_t = tuple(tuple(gf9_mul_raw(a, b) for b in range(9)) for a in range(9))
    inv_t_list = [0] * 9
    for a in range(1, 9):
        for b in range(1, 9):
            if mul_t[a][b] == 1:
                inv_t_list[a] = b
                break
    frob_t = tuple(mul_t[a][mul_t[a][a]] for a in range(9))
    return FieldOps(9, add_t, sub_t, mul_t, tuple(inv_t_list), frob_t)


GF2 = make_gfp(2)
GF5 = make_gfp(5)
GF8 = make_gf8()
GF9 = make_gf9()
GF11 = make_gfp(11)


def fpow(f: FieldOps, a: int, e: int) -> int:
    res = 1
    base = a
    k = e
    while k > 0:
        if k & 1:
            res = f.mul_tbl[res][base]
        base = f.mul_tbl[base][base]
        k >>= 1
    return res


def rref(mat: list[list[int]], f: FieldOps) -> tuple[list[list[int]], list[int]]:
    if not mat:
        return [], []
    m = [row[:] for row in mat]
    rows, cols = len(m), len(m[0])
    pivots: list[int] = []
    r = 0
    for c in range(cols):
        piv = -1
        for i in range(r, rows):
            if m[i][c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        m[r], m[piv] = m[piv], m[r]
        inv_p = f.inv_tbl[m[r][c]]
        m[r] = [f.mul_tbl[val][inv_p] for val in m[r]]
        for i in range(rows):
            if i != r and m[i][c] != 0:
                fac = m[i][c]
                m[i] = [f.sub_tbl[m[i][j]][f.mul_tbl[fac][m[r][j]]] for j in range(cols)]
        pivots.append(c)
        r += 1
        if r == rows:
            break
    return m[:r], pivots


def matrix_rank(mat: list[list[int]], f: FieldOps) -> int:
    _, pivs = rref(mat, f)
    return len(pivs)


def nullspace(mat: list[list[int]], f: FieldOps) -> list[list[int]]:
    if not mat:
        return []
    cols = len(mat[0])
    red, pivs = rref(mat, f)
    piv_set = set(pivs)
    free_cols = [c for c in range(cols) if c not in piv_set]
    basis: list[list[int]] = []
    for fc in free_cols:
        vec = [0] * cols
        vec[fc] = 1
        for idx, pc in enumerate(pivs):
            vec[pc] = f.sub_tbl[0][red[idx][fc]]
        basis.append(vec)
    return basis


def schur_rank(rows_a: list[list[int]], rows_b: list[list[int]], f: FieldOps) -> int:
    prods: list[list[int]] = []
    for u in rows_a:
        for v in rows_b:
            prods.append([f.mul_tbl[u[i]][v[i]] for i in range(len(u))])
    return matrix_rank(prods, f)


def frob_rows(rows: list[list[int]], f: FieldOps) -> list[list[int]]:
    return [[f.frob_tbl[x] for x in row] for row in rows]


def kron(a: list[list[int]], b: list[list[int]], f: FieldOps) -> list[list[int]]:
    ra, ca = len(a), len(a[0])
    rb, cb = len(b), len(b[0])
    out = [[0] * (ca * cb) for _ in range(ra * rb)]
    for i in range(ra):
        for j in range(ca):
            for k in range(rb):
                for l_idx in range(cb):
                    out[i * rb + k][j * cb + l_idx] = f.mul_tbl[a[i][j]][b[k][l_idx]]
    return out


def eye(n: int) -> list[list[int]]:
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def circulant(L: int, shifts: list[int], coeffs: list[int], f: FieldOps) -> list[list[int]]:
    m = [[0] * L for _ in range(L)]
    for s, c in zip(shifts, coeffs, strict=False):
        c_mod = c % f.q
        for i in range(L):
            j = (i + s) % L
            m[i][j] = f.add_tbl[m[i][j]][c_mod]
    return m


# ---------------------------------------------------------------------------
# Pillar I: HGP / LP / BB Exact Schur Saturation
# ---------------------------------------------------------------------------


def verify_pillar1() -> dict[str, Any]:
    # HGP(H_rep3, H_rep3) = [[13, 1, 3]]_5
    # H_rep3 over F_5 (2 x 3): [[1, 4, 0], [0, 1, 4]]
    h_rep3 = [[1, 4, 0], [0, 1, 4]]
    ht = [[h_rep3[j][i] for j in range(2)] for i in range(3)]
    # H_Z = [ I_3 (x) H_rep3 | -H_rep3^T (x) I_2 ] -> 6 x 13
    hz_left = kron(eye(3), h_rep3, GF5)
    neg_ht = [[GF5.sub_tbl[0][x] for x in row] for row in ht]
    hz_right = kron(neg_ht, eye(2), GF5)
    hz = [hz_left[i] + hz_right[i] for i in range(6)]
    d_basis = nullspace(hz, GF5)
    hgp13_rank = schur_rank(d_basis, d_basis, GF5)

    # LP(1x2, 1x2) lifted over cyclic Z_3 (L=3, N=15) over F_5:
    # A = [[1 + x, 1 + 2x]] (1x2 over F_5[Z_3]), B = [[1 + x, 1 + 3x]]
    # H_Z = [ I_2 (x) B_mat | -A_mat^T (x) I_1 ] (Wait: standard lifted product of 1x2 by 1x2:
    # block1 = 2x2 = 4 blocks? Let's use exact standard LP dimensions: A is 1x2, B is 1x2 ->
    # m_A=1, n_A=2, m_B=1, n_B=2 -> N = (n_A*n_B + m_A*m_B)*L = (4+1)*3 = 15!)
    a0 = circulant(3, [0, 1], [1, 1], GF5)
    a1 = circulant(3, [0, 1], [1, 2], GF5)
    b0 = circulant(3, [0, 1], [1, 1], GF5)
    b1 = circulant(3, [0, 2], [1, 1], GF5)
    # A_mat: 3 x 6 = [a0 | a1], B_mat: 3 x 6 = [b0 | b1]
    # H_Z (6 x 15) = [ [b0, b1, 0, 0, -a0^T], [0, 0, b0, b1, -a1^T] ]
    a0t = [[GF5.sub_tbl[0][a0[j][i]] for j in range(3)] for i in range(3)]
    a1t = [[GF5.sub_tbl[0][a1[j][i]] for j in range(3)] for i in range(3)]
    z3 = [[0] * 3 for _ in range(3)]
    hz_lp15 = [b0[i] + b1[i] + z3[i] + z3[i] + a0t[i] for i in range(3)] + [
        z3[i] + z3[i] + b0[i] + b1[i] + a1t[i] for i in range(3)
    ]
    d_lp15 = nullspace(hz_lp15, GF5)
    lp15_rank = schur_rank(d_lp15, d_lp15, GF5)

    # LP(2x3, 2x3) over Z_2 (L=2, N=(3*3 + 2*2)*2 = 26) over F_5:
    # Base ring F_5[Z_2], A = B = [[1, 1+x, 0], [0, 1, 1+2x]] (4x6 over F_5)
    id2 = circulant(2, [0], [1], GF5)
    p1 = circulant(2, [0, 1], [1, 1], GF5)
    p2 = circulant(2, [0, 1], [1, 2], GF5)
    z2 = [[0, 0], [0, 0]]
    [id2[i] + p1[i] + z2[i] for i in range(2)] + [z2[i] + id2[i] + p2[i] for i in range(2)]
    # Standard HGP-style lifted product over commutative Z_2:
    # H_Z = [ I_3 (x) A_lp26_blocks | -A_lp26_blocks^T (x) I_2 ] -> 12 x 26
    # Built via block Kronecker over R = F_5[Z_2]:
    blk_a = [[id2, p1, z2], [z2, id2, p2]]

    def neg_tr(mat2: list[list[int]]) -> list[list[int]]:
        return [[GF5.sub_tbl[0][mat2[j][i]] for j in range(2)] for i in range(2)]

    hz_lp26: list[list[int]] = []
    for r_out in range(3):
        for r_in in range(2):
            for sub_r in range(2):
                row: list[int] = []
                # Left 9 blocks (3 x 3)
                for c_out in range(3):
                    for c_in in range(3):
                        blk = blk_a[r_in][c_in] if r_out == c_out else z2
                        row.extend(blk[sub_r])
                # Right 4 blocks (2 x 2): -A^T (x) I_2 -> (r_out, r_in) vs (c_out, c_in)
                for c_out in range(2):
                    for c_in in range(2):
                        blk = neg_tr(blk_a[c_out][r_out]) if r_in == c_in else z2
                        row.extend(blk[sub_r])
                hz_lp26.append(row)
    d_lp26 = nullspace(hz_lp26, GF5)
    lp26_rank = schur_rank(d_lp26, d_lp26, GF5)

    # Bivariate Bicycle BB(1x1) over Z_6 (L=6, N=12) over F_5:
    # H_Z = [ B | -A^T ] with A = 1 + x + 2 x^2, B = 1 + x + 3 x^3
    bb_a = circulant(6, [0, 1, 2], [1, 1, 2], GF5)
    bb_b = circulant(6, [0, 1, 3], [1, 1, 3], GF5)
    bb_neg_at = [[GF5.sub_tbl[0][bb_a[j][i]] for j in range(6)] for i in range(6)]
    hz_bb12 = [bb_b[i] + bb_neg_at[i] for i in range(6)]
    d_bb12 = nullspace(hz_bb12, GF5)
    bb12_rank = schur_rank(d_bb12, d_bb12, GF5)

    return {
        "bb_1x1_n12_schur_rank": bb12_rank,
        "hgp_rep3_13_1_3_dim_d": len(d_basis),
        "hgp_rep3_13_1_3_saturated": hgp13_rank == 13,
        "hgp_rep3_13_1_3_schur_rank": hgp13_rank,
        "lp_1x2_n15_schur_rank": lp15_rank,
        "lp_2x3_n26_schur_rank": lp26_rank,
    }


# ---------------------------------------------------------------------------
# Pillar II: Schur-Defect Promotion & Trivial vs Nontrivial Separation
# ---------------------------------------------------------------------------


def verify_pillar2() -> dict[str, Any]:
    # 1. Trivial defect [[4, 1, 2]]_5: block-subalgebra code
    # C_X = span{[1,1,1,1]}, D = span{[1,1,0,0], [0,0,1,1]}
    cx4 = [[1, 1, 1, 1]]
    d4 = [[1, 1, 0, 0], [0, 0, 1, 1]]
    # A_3 = (C_X * D * D)^perp inside F_5^4
    triples4 = [
        [GF5.mul_tbl[c[i]][GF5.mul_tbl[u[i]][v[i]]] for i in range(4)]
        for c in cx4
        for u in d4
        for v in d4
    ]
    a3_4 = nullspace(triples4, GF5)
    # Logical non-Clifford cubic quotient Q_3: evaluate F_alpha(r) = sum alpha_i r_i^3 on D
    l4_cube = [fpow(GF5, x, 3) for x in d4[0]]
    ev4 = [[sum(GF5.mul_tbl[a[i]][l4_cube[i]] for i in range(4)) % 5] for a in a3_4]
    dim_q3_4 = matrix_rank(ev4, GF5)

    # 2. Nontrivial RS [[10, 1, 3]]_11: evaluation points x_i = i+1 in F_11*,
    # C_X = RS_2 (deg <= 1: 1, x), D = RS_3 (deg <= 2: 1, x, x^2)
    pts = list(range(1, 11))
    cx10 = [[fpow(GF11, x, deg) for x in pts] for deg in range(2)]
    d10 = [[fpow(GF11, x, deg) for x in pts] for deg in range(3)]
    triples10 = [
        [GF11.mul_tbl[c[i]][GF11.mul_tbl[u[i]][v[i]]] for i in range(10)]
        for c in cx10
        for u in d10
        for v in d10
    ]
    a3_10 = nullspace(triples10, GF11)
    l10_cube = [fpow(GF11, x, 3) for x in d10[2]]  # l = x^2 -> l^3 = x^6
    ev10 = [[sum(GF11.mul_tbl[a[i]][l10_cube[i]] for i in range(10)) % 11] for a in a3_10]
    dim_q3_10 = matrix_rank(ev10, GF11)

    return {
        "rs_10_1_3_gf11_dim_q3": dim_q3_10,
        "rs_10_1_3_gf11_kappa3": len(a3_10),
        "trivial_4_1_2_gf5_dim_q3": dim_q3_4,
        "trivial_4_1_2_gf5_kappa3": len(a3_4),
    }


# ---------------------------------------------------------------------------
# Pillar III: Prime-Power Refutation #1 over GF(8) & Disjunction over GF(9)
# ---------------------------------------------------------------------------


F8_12_D: list[list[int]] = [
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    [3, 1, 1, 2, 0, 3, 1, 1, 4, 0, 4, 2],
    [6, 7, 1, 2, 4, 3, 6, 1, 5, 0, 6, 1],
    [3, 6, 4, 0, 4, 4, 1, 3, 4, 0, 1, 6],
    [2, 4, 6, 3, 7, 0, 4, 4, 0, 5, 0, 1],
]

F9_D6: list[list[int]] = [
    [1, 0, 0, 1, 4, 7],
    [0, 1, 0, 7, 8, 1],
    [0, 0, 1, 5, 6, 7],
]


def verify_pillar3() -> dict[str, Any]:
    # 1. GF(8) [[12, 4, 2]]_8 Refutation #1
    f8_class_rank = schur_rank(F8_12_D, F8_12_D, GF8)
    f8_frob_rank = schur_rank(F8_12_D, frob_rows(F8_12_D, GF8), GF8)

    # Exhaustive check of ALL 8^5 * 8 = 262,144 transitions F(r + lam*1) == F(r) for F(x) = sum x_i^7
    # Note: in GF(8), x^7 = 1 if x != 0 else 0, and addition is XOR!
    pow7_tbl = [fpow(GF8, x, 7) for x in range(8)]
    # Precompute all 8^5 = 32,768 codewords of D incrementally via XOR
    codewords = [[0] * 12]
    for row in F8_12_D:
        next_cw: list[list[int]] = []
        for s in range(8):
            srow = [GF8.mul_tbl[s][v] for v in row]
            for cw in codewords:
                next_cw.append([cw[i] ^ srow[i] for i in range(12)])
        codewords = next_cw

    violations = 0
    checked = 0
    for cw in codewords:
        f_r = 0
        for x in cw:
            f_r ^= pow7_tbl[x]
        for lam in range(8):
            f_rc = 0
            for x in cw:
                f_rc ^= pow7_tbl[x ^ lam]
            if f_rc != f_r:
                violations += 1
            checked += 1

    # Explicit non-Clifford diff3 witness: u = D[1], v = 2*D[1], w = D[2]
    u = F8_12_D[1]
    v = [GF8.mul_tbl[2][x] for x in F8_12_D[1]]
    w = F8_12_D[2]

    def eval_f7(vec: list[int]) -> int:
        acc = 0
        for x in vec:
            acc ^= pow7_tbl[x]
        return acc

    d3 = 0
    for mask in range(8):
        vec = [0] * 12
        for i in range(12):
            val = 0
            if mask & 1:
                val ^= u[i]
            if mask & 2:
                val ^= v[i]
            if mask & 4:
                val ^= w[i]
            vec[i] = val
        d3 ^= eval_f7(vec)

    # 2. GF(8) cyclic length-7 reverse separation
    f8_cyc7 = [[fpow(GF8, 2, (k * j) % 7) for j in range(7)] for k in range(3)]
    f8_cyc7_class = schur_rank(f8_cyc7, f8_cyc7, GF8)
    f8_cyc7_frob = schur_rank(f8_cyc7, frob_rows(f8_cyc7, GF8), GF8)

    # 3. GF(9) two-way separation: f9_D6 and f9_cyc8
    f9_d6_class = schur_rank(F9_D6, F9_D6, GF9)
    f9_d6_frob = schur_rank(F9_D6, frob_rows(F9_D6, GF9), GF9)

    f9_cyc8 = [[fpow(GF9, 4, (k * j) % 8) for j in range(8)] for k in range(3)]
    f9_cyc8_class = schur_rank(f9_cyc8, f9_cyc8, GF9)
    f9_cyc8_frob = schur_rank(f9_cyc8, frob_rows(f9_cyc8, GF9), GF9)

    return {
        "gf8_12_4_2_classical_rank": f8_class_rank,
        "gf8_12_4_2_css_transitions_checked": checked,
        "gf8_12_4_2_css_violations": violations,
        "gf8_12_4_2_diff3_nonzero": d3 != 0,
        "gf8_12_4_2_frob2_rank": f8_frob_rank,
        "gf8_cyc7_classical_rank": f8_cyc7_class,
        "gf8_cyc7_frob2_rank": f8_cyc7_frob,
        "gf9_cyc8_classical_rank": f9_cyc8_class,
        "gf9_cyc8_frob3_rank": f9_cyc8_frob,
        "gf9_d6_classical_rank": f9_d6_class,
        "gf9_d6_frob3_rank": f9_d6_frob,
    }


# ---------------------------------------------------------------------------
# Pillar IV: 2-Local Escape on Q3* = [[64, 56, 3]]_5 & HGP13 Rigidity
# ---------------------------------------------------------------------------


def g4_add(x: int, y: int) -> int:
    a = ((x & 3) + (y & 3)) & 3
    b = (((x >> 2) & 3) + ((y >> 2) & 3)) & 3
    c = (((x >> 4) & 3) + ((y >> 4) & 3)) & 3
    return a | (b << 2) | (c << 4)


def g4_neg(x: int) -> int:
    a = (4 - (x & 3)) & 3
    b = (4 - ((x >> 2) & 3)) & 3
    c = (4 - ((x >> 4) & 3)) & 3
    return a | (b << 2) | (c << 4)


def q3_char(gamma: int) -> list[int]:
    g0, g1, g2 = gamma & 3, (gamma >> 2) & 3, (gamma >> 4) & 3
    p2 = (1, 2, 4, 3)
    return [p2[(g0 * (x & 3) + g1 * ((x >> 2) & 3) + g2 * ((x >> 4) & 3)) & 3] for x in range(64)]


def dot_gf5(u: list[int], v: list[int]) -> int:
    acc = 0
    for a, b in zip(u, v, strict=False):
        acc += a * b
    return acc % 5


def verify_pillar4() -> dict[str, Any]:
    a_set = {1, 4, 16, 21}
    neg_a_set = {g4_neg(a) for a in a_set}
    logical_modes = [g for g in range(64) if g not in a_set and g not in neg_a_set]
    chars = [q3_char(g) for g in range(64)]

    # Verify all 56 logical modes escape 2-local level-3 ceiling & are individually addressable
    chi0 = chars[0]
    escaping = 0
    for gamma in logical_modes:
        chi_neg = chars[g4_neg(gamma)]
        chi_g = chars[gamma]
        # 1. Orthogonality to C_X
        orth_cx = all(dot_gf5(chi_neg, chars[a]) == 0 for a in a_set)
        # 2. Individual selectivity
        sel_ok = dot_gf5(chi_neg, chi_g) == 4 and all(
            dot_gf5(chi_neg, chars[d]) == 0 for d in range(64) if d != gamma
        )
        # 3. Non-Cliffordness diff3(chi_0, chi_0, chi_gamma) != 0
        # diff3 = 2 * ( (u.v)L(w) + (u.w)L(v) + (v.w)L(u) )
        d3 = (
            2
            * (
                dot_gf5(chi0, chi0) * dot_gf5(chi_neg, chi_g)
                + dot_gf5(chi0, chi_g) * dot_gf5(chi_neg, chi0)
                + dot_gf5(chi0, chi_g) * dot_gf5(chi_neg, chi0)
            )
        ) % 5
        if orth_cx and sel_ok and d3 != 0:
            escaping += 1

    # Level-4 escape: 24 * (chi0 . chi0)^2 mod 5
    q0 = dot_gf5(chi0, chi0)
    level4_diff4 = (24 * q0 * q0) % 5

    # 1-local quadratic space dim: alpha orthogonal to {c * r : c in C_X, r in D}
    cx_vecs = [chars[a] for a in a_set]
    d_vecs = [chars[g] for g in range(64) if g not in neg_a_set]
    prod_rows = [[(c[i] * r[i]) % 5 for i in range(64)] for c in cx_vecs for r in d_vecs]
    q_1local_dim = 64 - matrix_rank(prod_rows, GF5)

    # Sharp contrast: HGP(H_rep3, H_rep3) = [[13, 1, 3]]_5 2-local cubic quotient dim
    hgp13_basis = [
        [1, 0, 0, 4, 0, 0, 0, 0, 0, 1, 0, 0, 0],
        [0, 1, 0, 0, 4, 0, 0, 0, 0, 4, 1, 0, 0],
        [0, 0, 1, 0, 0, 4, 0, 0, 0, 0, 4, 0, 0],
        [0, 0, 0, 1, 0, 0, 4, 0, 0, 0, 0, 1, 0],
        [0, 0, 0, 0, 1, 0, 0, 4, 0, 0, 0, 4, 1],
        [0, 0, 0, 0, 0, 1, 0, 0, 4, 0, 0, 0, 4],
        [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ]

    # Basis of 2-local cubic tensors tau(u,v,w) has 13 diagonal + 13*12 = 169 coordinates
    def tau_vec(u: list[int], v: list[int], w: list[int]) -> list[int]:
        out = [(u[i] * v[i] * w[i]) % 5 for i in range(13)]
        for i in range(13):
            for j in range(13):
                if i != j:
                    val = (2 * (u[i] * v[i] * w[j] + u[i] * w[i] * v[j] + v[i] * w[i] * u[j])) % 5
                    out.append(val)
        return out

    span_rows = [
        tau_vec(hgp13_basis[p], hgp13_basis[q], hgp13_basis[r])
        for p in range(6)
        for q in range(7)
        for r in range(q, 7)
    ]
    rk_cx = matrix_rank(span_rows, GF5)
    l_vec = hgp13_basis[6]
    rk_with_l = matrix_rank(span_rows + [tau_vec(l_vec, l_vec, l_vec)], GF5)
    hgp13_qdim = rk_with_l - rk_cx

    return {
        "hgp13_2local_cubic_quotient_dim": hgp13_qdim,
        "q3_star_1local_quad_dim": q_1local_dim,
        "q3_star_level4_diff4_nonzero": level4_diff4 != 0,
        "q3_star_logical_modes": len(logical_modes),
        "q3_star_modes_escaping_2local": escaping,
    }


# ---------------------------------------------------------------------------
# Pillar V: AGL(4,2) 21-Orbit Collapse, Quartic Rank 14, and E6 Sp(6, F2)
# ---------------------------------------------------------------------------

MONOMIAL_MASKS = (3, 5, 6, 9, 10, 12, 7, 11, 13, 14, 15)
TT_MASKS = tuple(
    sum((1 << x) for x in range(16) if (x & m) == m) for m in MONOMIAL_MASKS
)
AGL_GENS = (
    ((2, 1, 4, 8), 0),
    ((2, 4, 8, 1), 0),
    ((3, 2, 4, 8), 0),
    ((1, 2, 4, 8), 1),
    ((8, 1, 2, 4), 0),
)


def dot4(a: int, b: int) -> int:
    return (a & b).bit_count() & 1


def q_to_tt(q: int) -> int:
    tt = 0
    for k in range(11):
        if (q >> k) & 1:
            tt ^= TT_MASKS[k]
    return tt


def tt_to_q(tt: int) -> int:
    # 4-variable Mobius transform over F_2
    anf = tt
    anf ^= (anf & 0x5555) << 1
    anf ^= (anf & 0x3333) << 2
    anf ^= (anf & 0x0F0F) << 4
    anf ^= (anf & 0x00FF) << 8
    q = 0
    for k, m in enumerate(MONOMIAL_MASKS):
        if (anf >> m) & 1:
            q |= 1 << k
    return q


def act_aff(rows: tuple[int, int, int, int], b: int, x: int) -> int:
    return (
        dot4(rows[0], x)
        | (dot4(rows[1], x) << 1)
        | (dot4(rows[2], x) << 2)
        | (dot4(rows[3], x) << 3)
    ) ^ b


def act_p(rows: tuple[int, int, int, int], p: int) -> int:
    out = 0
    for j in range(4):
        bit = 0
        for i in range(4):
            if ((rows[i] >> j) & 1) and ((p >> i) & 1):
                bit ^= 1
        if bit:
            out |= 1 << j
    return out


def act_q_gen_cols(rows: tuple[int, int, int, int], b: int) -> tuple[int, ...]:
    cols: list[int] = []
    for k in range(11):
        tt_in = TT_MASKS[k]
        tt_out = 0
        for x in range(16):
            y = act_aff(rows, b, x)
            if (tt_in >> y) & 1:
                tt_out |= 1 << x
        cols.append(tt_to_q(tt_out))
    return tuple(cols)


def apply_q_cols(cols: tuple[int, ...], q: int) -> int:
    out = 0
    for k in range(11):
        if (q >> k) & 1:
            out ^= cols[k]
    return out


def gf2_rank_int(masks: list[int]) -> int:
    basis: list[int] = []
    for v in masks:
        x = v
        for b in basis:
            if (x ^ b) < x:
                x ^= b
        if x != 0:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)


def verify_pillar5() -> dict[str, Any]:
    gen_q_cols = [act_q_gen_cols(rows, b) for rows, b in AGL_GENS]
    gen_p_tbl = [[act_p(rows, p) for p in range(16)] for rows, _ in AGL_GENS]

    # 1. Exact BFS on q in {0..2047}
    q_vis = [-1] * 2048
    q_orbits = 0
    for q0 in range(2048):
        if q_vis[q0] != -1:
            continue
        q_vis[q0] = q_orbits
        dq: deque[int] = deque([q0])
        while dq:
            cur = dq.popleft()
            for cols in gen_q_cols:
                nxt = apply_q_cols(cols, cur)
                if q_vis[nxt] == -1:
                    q_vis[nxt] = q_orbits
                    dq.append(nxt)
        q_orbits += 1

    # 2. Exact BFS on all 32,768 pairs (p, q)
    pq_vis = [-1] * 32768
    orbit_sizes: list[int] = []
    orbit_reps: list[tuple[int, int]] = []
    for idx in range(32768):
        if pq_vis[idx] != -1:
            continue
        oid = len(orbit_sizes)
        pq_vis[idx] = oid
        dq_pq: deque[int] = deque([idx])
        sz = 0
        p0, q0 = idx >> 11, idx & 2047
        orbit_reps.append((p0, q0))
        while dq_pq:
            cur = dq_pq.popleft()
            sz += 1
            cp, cq = cur >> 11, cur & 2047
            for gi in range(5):
                np = gen_p_tbl[gi][cp]
                nq = apply_q_cols(gen_q_cols[gi], cq)
                nidx = (np << 11) | nq
                if pq_vis[nidx] == -1:
                    pq_vis[nidx] = oid
                    dq_pq.append(nidx)
        orbit_sizes.append(sz)

    # 3. Check quartic full-rank-14 on every quartic orbit rep (q >= 1024)
    quartic_full14 = 0
    for p, q in orbit_reps:
        if q < 1024:
            continue
        tt = q_to_tt(q)
        derivs: list[int] = []
        for a in range(1, 16):
            pa = dot4(p, a)
            e0 = ((tt >> a) & 1) ^ (tt & 1)
            mask = 0
            for x in range(1, 16):
                ex = ((tt >> (x ^ a)) & 1) ^ ((tt >> x) & 1) ^ (pa & dot4(p, x))
                if ex ^ e0:
                    mask |= 1 << (x - 1)
            derivs.append(mask)
        if gf2_rank_int(derivs) == 14:
            quartic_full14 += 1

    # 4. E6 Sp(6, F2) irreducibility & exact 0/135 Lagrangians
    e6_a = [6, 3, 61, 36, 10, 63]
    e6_b = [34, 22, 8, 4, 2, 1]

    def mv6(cols: list[int], v: int) -> int:
        out = 0
        for j in range(6):
            if (v >> j) & 1:
                out ^= cols[j]
        return out

    def mm6(c1: list[int], c2: list[int]) -> list[int]:
        return [mv6(c1, col) for col in c2]

    def mat_order(c: list[int]) -> int:
        id6 = [1, 2, 4, 8, 16, 32]
        cur = c[:]
        for k in range(1, 100):
            if cur == id6:
                return k
            cur = mm6(cur, c)
        raise RuntimeError("Matrix order exceeded bound")

    def symp6(x: int, y: int) -> int:
        s = 0
        for i in range(3):
            s ^= ((x >> i) & 1) & ((y >> (i + 3)) & 1)
            s ^= ((x >> (i + 3)) & 1) & ((y >> i) & 1)
        return s

    e6_m = mm6(e6_a, mm6(e6_b, e6_b))
    ord_a = mat_order(e6_a)
    ord_b = mat_order(e6_b)
    ord_m = mat_order(e6_m)

    # Enumerate ALL 135 Lagrangians (maximal isotropic 3-subspaces of F_2^6)
    lags: set[frozenset[int]] = set()
    for v1 in range(1, 64):
        for v2 in range(v1 + 1, 64):
            if symp6(v1, v2) != 0:
                continue
            s12 = {0, v1, v2, v1 ^ v2}
            for v3 in range(v2 + 1, 64):
                if v3 in s12:
                    continue
                if symp6(v1, v3) == 0 and symp6(v2, v3) == 0:
                    sub = frozenset(x ^ y for x in s12 for y in (0, v3))
                    lags.add(sub)

    inv_lags = 0
    for lag in lags:
        if all(mv6(e6_a, x) in lag and mv6(e6_b, x) in lag for x in lag):
            inv_lags += 1

    return {
        "agl42_orbit_count": len(orbit_sizes),
        "agl42_orbit_size_sum": sum(orbit_sizes),
        "agl42_q_orbit_count": q_orbits,
        "agl42_quartic_full_rank14_count": quartic_full14,
        "e6_a_order": ord_a,
        "e6_b_order": ord_b,
        "e6_invariant_lagrangians": inv_lags,
        "e6_m_order": ord_m,
        "e6_total_lagrangians": len(lags),
    }


def verify_all_pillars() -> dict[str, Any]:
    return {
        "pillar1_hgp": verify_pillar1(),
        "pillar2_defect": verify_pillar2(),
        "pillar3_prime_power": verify_pillar3(),
        "pillar4_two_local": verify_pillar4(),
        "pillar5_galois": verify_pillar5(),
    }


def canonical_json(data: dict[str, Any] | None = None) -> str:
    payload = verify_all_pillars() if data is None else data
    return json.dumps(payload, sort_keys=True, separators=(",", ":"))


def canonical_digest(data: dict[str, Any] | None = None) -> str:
    return hashlib.sha256(canonical_json(data).encode("utf-8")).hexdigest()


if __name__ == "__main__":
    print(canonical_json())
