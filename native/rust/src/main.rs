// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
//! Safe Rust (`#![forbid(unsafe_code)]`) exact algebraic verifier for Pillars I-V.
//! Zero floating-point arithmetic, zero external crate dependencies.

#![forbid(unsafe_code)]
#![deny(clippy::all)]

use std::collections::{BTreeSet, VecDeque};

#[derive(Clone)]
struct FieldOps {
    q: usize,
    add: [[u8; 16]; 16],
    sub: [[u8; 16]; 16],
    mul: [[u8; 16]; 16],
    inv: [u8; 16],
    frob: [u8; 16],
}

impl FieldOps {
    fn gfp(p: usize) -> Self {
        let mut f = Self {
            q: p,
            add: [[0; 16]; 16],
            sub: [[0; 16]; 16],
            mul: [[0; 16]; 16],
            inv: [0; 16],
            frob: [0; 16],
        };
        for a in 0..p {
            f.frob[a] = a as u8;
            for b in 0..p {
                f.add[a][b] = ((a + b) % p) as u8;
                f.sub[a][b] = ((a + p - b) % p) as u8;
                f.mul[a][b] = ((a * b) % p) as u8;
                if a > 0 && (a * b) % p == 1 {
                    f.inv[a] = b as u8;
                }
            }
        }
        f
    }

    fn gf8() -> Self {
        let mut f = Self {
            q: 8,
            add: [[0; 16]; 16],
            sub: [[0; 16]; 16],
            mul: [[0; 16]; 16],
            inv: [0; 16],
            frob: [0; 16],
        };
        for a in 0..8usize {
            for b in 0..8usize {
                f.add[a][b] = (a ^ b) as u8;
                f.sub[a][b] = (a ^ b) as u8;
                let mut aa = a as u8;
                let mut bb = b as u8;
                let mut acc = 0u8;
                for _ in 0..3 {
                    if (bb & 1) != 0 {
                        acc ^= aa;
                    }
                    bb >>= 1;
                    aa <<= 1;
                    if (aa & 8) != 0 {
                        aa ^= 0x0B;
                    }
                }
                f.mul[a][b] = acc & 7;
                if a > 0 && f.mul[a][b] == 1 {
                    f.inv[a] = b as u8;
                }
            }
            f.frob[a] = f.mul[a][a];
        }
        f
    }

    fn gf9() -> Self {
        let mut f = Self {
            q: 9,
            add: [[0; 16]; 16],
            sub: [[0; 16]; 16],
            mul: [[0; 16]; 16],
            inv: [0; 16],
            frob: [0; 16],
        };
        let add9 = |x: usize, y: usize| -> u8 {
            (((x % 3 + y % 3) % 3) + 3 * ((x / 3 + y / 3) % 3)) as u8
        };
        let neg9 = |x: usize| -> usize { ((3 - x % 3) % 3) + 3 * ((3 - x / 3) % 3) };
        let mul9 = |x: usize, y: usize| -> u8 {
            let (a1, b1) = (x % 3, x / 3);
            let (a2, b2) = (y % 3, y / 3);
            (((a1 * a2 + 2 * b1 * b2) % 3) + 3 * ((a1 * b2 + b1 * a2) % 3)) as u8
        };
        for a in 0..9usize {
            for b in 0..9usize {
                f.add[a][b] = add9(a, b);
                f.sub[a][b] = add9(a, neg9(b));
                f.mul[a][b] = mul9(a, b);
                if a > 0 && f.mul[a][b] == 1 {
                    f.inv[a] = b as u8;
                }
            }
            let a2 = f.mul[a][a] as usize;
            f.frob[a] = f.mul[a][a2];
        }
        f
    }

    fn pow(&self, a: u8, mut e: usize) -> u8 {
        let mut res = 1u8;
        let mut base = a;
        while e > 0 {
            if (e & 1) != 0 {
                res = self.mul[res as usize][base as usize];
            }
            base = self.mul[base as usize][base as usize];
            e >>= 1;
        }
        res
    }
}

fn rref(mut m: Vec<Vec<u8>>, f: &FieldOps) -> (Vec<Vec<u8>>, Vec<usize>) {
    if m.is_empty() {
        return (Vec::new(), Vec::new());
    }
    let rows = m.len();
    let cols = m[0].len();
    let mut pivs = Vec::new();
    let mut r = 0usize;
    for c in 0..cols {
        if r == rows {
            break;
        }
        let mut piv = None;
        for (i, row) in m.iter().enumerate().skip(r) {
            if row[c] != 0 {
                piv = Some(i);
                break;
            }
        }
        let Some(p) = piv else { continue };
        m.swap(r, p);
        let invp = f.inv[m[r][c] as usize] as usize;
        for val in &mut m[r] {
            *val = f.mul[*val as usize][invp];
        }
        let pivot_row = m[r].clone();
        for (i, row) in m.iter_mut().enumerate() {
            if i != r && row[c] != 0 {
                let fac = row[c] as usize;
                for j in 0..cols {
                    let prod = f.mul[fac][pivot_row[j] as usize] as usize;
                    row[j] = f.sub[row[j] as usize][prod];
                }
            }
        }
        pivs.push(c);
        r += 1;
    }
    m.truncate(r);
    (m, pivs)
}

fn matrix_rank(m: &[Vec<u8>], f: &FieldOps) -> usize {
    rref(m.to_vec(), f).1.len()
}

fn nullspace(m: &[Vec<u8>], f: &FieldOps) -> Vec<Vec<u8>> {
    if m.is_empty() {
        return Vec::new();
    }
    let cols = m[0].len();
    let (red, pivs) = rref(m.to_vec(), f);
    let mut is_piv = vec![false; cols];
    for &c in &pivs {
        is_piv[c] = true;
    }
    let mut basis = Vec::new();
    for (fc, &isp) in is_piv.iter().enumerate() {
        if isp {
            continue;
        }
        let mut vec = vec![0u8; cols];
        vec[fc] = 1;
        for (idx, &pc) in pivs.iter().enumerate() {
            vec[pc] = f.sub[0][red[idx][fc] as usize];
        }
        basis.push(vec);
    }
    basis
}

fn schur_rank(a: &[Vec<u8>], b: &[Vec<u8>], f: &FieldOps) -> usize {
    let mut prods = Vec::with_capacity(a.len() * b.len());
    for u in a {
        for v in b {
            let p: Vec<u8> = u
                .iter()
                .zip(v.iter())
                .map(|(&x, &y)| f.mul[x as usize][y as usize])
                .collect();
            prods.push(p);
        }
    }
    matrix_rank(&prods, f)
}

fn frob_rows(m: &[Vec<u8>], f: &FieldOps) -> Vec<Vec<u8>> {
    m.iter()
        .map(|row| row.iter().map(|&x| f.frob[x as usize]).collect())
        .collect()
}

fn circulant(l: usize, shifts: &[usize], coeffs: &[usize], f: &FieldOps) -> Vec<Vec<u8>> {
    let mut m = vec![vec![0u8; l]; l];
    for (&s, &c) in shifts.iter().zip(coeffs.iter()) {
        let cm = c % f.q;
        for (i, row) in m.iter_mut().enumerate() {
            let j = (i + s) % l;
            row[j] = f.add[row[j] as usize][cm];
        }
    }
    m
}

fn neg_tr(m: &[Vec<u8>], f: &FieldOps) -> Vec<Vec<u8>> {
    let r = m.len();
    let c = m[0].len();
    let mut out = vec![vec![0u8; r]; c];
    for (i, row) in m.iter().enumerate() {
        for (j, &val) in row.iter().enumerate() {
            out[j][i] = f.sub[0][val as usize];
        }
    }
    out
}

fn dot4(a: usize, b: usize) -> usize {
    ((a & b).count_ones() & 1) as usize
}

fn gf2_rank_int(masks: &[usize]) -> usize {
    let mut basis: Vec<usize> = Vec::new();
    for &v in masks {
        let mut x = v;
        for &b in &basis {
            if (x ^ b) < x {
                x ^= b;
            }
        }
        if x != 0 {
            basis.push(x);
            basis.sort_by(|a, b| b.cmp(a));
        }
    }
    basis.len()
}

fn compute_canonical_json() -> String {
    let gf5 = FieldOps::gfp(5);
    let gf8 = FieldOps::gf8();
    let gf9 = FieldOps::gf9();
    let gf11 = FieldOps::gfp(11);

    // Pillar I
    let h_rep3 = vec![vec![1, 4, 0], vec![0, 1, 4]];
    let nht = neg_tr(&h_rep3, &gf5);
    let mut hz13 = vec![vec![0u8; 13]; 6];
    for b in 0..3 {
        for r in 0..2 {
            for c in 0..3 {
                hz13[b * 2 + r][b * 3 + c] = h_rep3[r][c];
            }
            for c in 0..2 {
                hz13[b * 2 + r][9 + c * 2 + r] = nht[b][c];
            }
        }
    }
    let d13 = nullspace(&hz13, &gf5);
    let hgp13_dim_d = d13.len();
    let hgp13_rank = schur_rank(&d13, &d13, &gf5);

    let a0 = circulant(3, &[0, 1], &[1, 1], &gf5);
    let a1 = circulant(3, &[0, 1], &[1, 2], &gf5);
    let b0 = circulant(3, &[0, 1], &[1, 1], &gf5);
    let b1 = circulant(3, &[0, 2], &[1, 1], &gf5);
    let na0t = neg_tr(&a0, &gf5);
    let na1t = neg_tr(&a1, &gf5);
    let mut hz15 = vec![vec![0u8; 15]; 6];
    for i in 0..3 {
        for j in 0..3 {
            hz15[i][j] = b0[i][j];
            hz15[i][3 + j] = b1[i][j];
            hz15[i][12 + j] = na0t[i][j];
            hz15[3 + i][6 + j] = b0[i][j];
            hz15[3 + i][9 + j] = b1[i][j];
            hz15[3 + i][12 + j] = na1t[i][j];
        }
    }
    let d15 = nullspace(&hz15, &gf5);
    let lp15_rank = schur_rank(&d15, &d15, &gf5);

    let id2 = circulant(2, &[0], &[1], &gf5);
    let p1 = circulant(2, &[0, 1], &[1, 1], &gf5);
    let p2 = circulant(2, &[0, 1], &[1, 2], &gf5);
    let z2 = vec![vec![0u8; 2]; 2];
    let blk_a = [
        [id2.clone(), p1.clone(), z2.clone()],
        [z2.clone(), id2.clone(), p2.clone()],
    ];
    let mut hz26 = Vec::new();
    for ro in 0..3 {
        for ri in 0..2 {
            for sr in 0..2 {
                let mut row = Vec::with_capacity(26);
                for co in 0..3 {
                    for cell in &blk_a[ri] {
                        let blk = if ro == co { cell } else { &z2 };
                        row.extend_from_slice(&blk[sr]);
                    }
                }
                for blk_row in &blk_a {
                    for ci in 0..2 {
                        let blk = if ri == ci {
                            neg_tr(&blk_row[ro], &gf5)
                        } else {
                            z2.clone()
                        };
                        row.extend_from_slice(&blk[sr]);
                    }
                }
                hz26.push(row);
            }
        }
    }
    let d26 = nullspace(&hz26, &gf5);
    let lp26_rank = schur_rank(&d26, &d26, &gf5);

    let bb_a = circulant(6, &[0, 1, 2], &[1, 1, 2], &gf5);
    let bb_b = circulant(6, &[0, 1, 3], &[1, 1, 3], &gf5);
    let bb_nat = neg_tr(&bb_a, &gf5);
    let mut hz12 = vec![vec![0u8; 12]; 6];
    for i in 0..6 {
        for j in 0..6 {
            hz12[i][j] = bb_b[i][j];
            hz12[i][6 + j] = bb_nat[i][j];
        }
    }
    let d12 = nullspace(&hz12, &gf5);
    let bb12_rank = schur_rank(&d12, &d12, &gf5);

    // Pillar II
    let cx4 = vec![vec![1u8, 1, 1, 1]];
    let d4 = vec![vec![1u8, 1, 0, 0], vec![0, 0, 1, 1]];
    let mut triples4 = Vec::new();
    for c in &cx4 {
        for u in &d4 {
            for v in &d4 {
                triples4.push(
                    (0..4)
                        .map(|i| gf5.mul[c[i] as usize][gf5.mul[u[i] as usize][v[i] as usize] as usize])
                        .collect(),
                );
            }
        }
    }
    let a3_4 = nullspace(&triples4, &gf5);
    let ev4: Vec<Vec<u8>> = a3_4
        .iter()
        .map(|a| {
            let mut s = 0u8;
            for i in 0..4 {
                let p = gf5.mul[a[i] as usize][gf5.pow(d4[0][i], 3) as usize];
                s = gf5.add[s as usize][p as usize];
            }
            vec![s]
        })
        .collect();
    let dim_q3_4 = matrix_rank(&ev4, &gf5);

    let cx10: Vec<Vec<u8>> = (0..2)
        .map(|deg| (1..=10u8).map(|x| gf11.pow(x, deg)).collect())
        .collect();
    let d10: Vec<Vec<u8>> = (0..3)
        .map(|deg| (1..=10u8).map(|x| gf11.pow(x, deg)).collect())
        .collect();
    let mut triples10 = Vec::new();
    for c in &cx10 {
        for u in &d10 {
            for v in &d10 {
                triples10.push(
                    (0..10)
                        .map(|i| gf11.mul[c[i] as usize][gf11.mul[u[i] as usize][v[i] as usize] as usize])
                        .collect(),
                );
            }
        }
    }
    let a3_10 = nullspace(&triples10, &gf11);
    let ev10: Vec<Vec<u8>> = a3_10
        .iter()
        .map(|a| {
            let mut s = 0u8;
            for i in 0..10 {
                let p = gf11.mul[a[i] as usize][gf11.pow(d10[2][i], 3) as usize];
                s = gf11.add[s as usize][p as usize];
            }
            vec![s]
        })
        .collect();
    let dim_q3_10 = matrix_rank(&ev10, &gf11);

    // Pillar III
    let f8_12_d = vec![
        vec![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
        vec![3, 1, 1, 2, 0, 3, 1, 1, 4, 0, 4, 2],
        vec![6, 7, 1, 2, 4, 3, 6, 1, 5, 0, 6, 1],
        vec![3, 6, 4, 0, 4, 4, 1, 3, 4, 0, 1, 6],
        vec![2, 4, 6, 3, 7, 0, 4, 4, 0, 5, 0, 1],
    ];
    let f8_class_rank = schur_rank(&f8_12_d, &f8_12_d, &gf8);
    let f8_frob_rank = schur_rank(&f8_12_d, &frob_rows(&f8_12_d, &gf8), &gf8);
    let pow7: [u8; 8] = std::array::from_fn(|x| gf8.pow(x as u8, 7));

    let mut codewords = vec![[0u8; 12]];
    for row in &f8_12_d {
        let mut next_cw = Vec::with_capacity(codewords.len() * 8);
        for mul_s in &gf8.mul[..8] {
            let mut srow = [0u8; 12];
            for i in 0..12 {
                srow[i] = mul_s[row[i] as usize];
            }
            for cw in &codewords {
                let mut nw = [0u8; 12];
                for i in 0..12 {
                    nw[i] = cw[i] ^ srow[i];
                }
                next_cw.push(nw);
            }
        }
        codewords = next_cw;
    }
    let mut css_checked = 0usize;
    let mut css_violations = 0usize;
    for cw in &codewords {
        let mut fr = 0u8;
        for &x in cw {
            fr ^= pow7[x as usize];
        }
        for lam in 0..8u8 {
            let mut frc = 0u8;
            for &x in cw {
                frc ^= pow7[(x ^ lam) as usize];
            }
            if frc != fr {
                css_violations += 1;
            }
            css_checked += 1;
        }
    }
    let mut d3_gf8 = 0u8;
    for mask in 0..8 {
        let mut s = 0u8;
        for (&d1, &d2) in f8_12_d[1].iter().zip(f8_12_d[2].iter()) {
            let mut x = 0u8;
            if (mask & 1) != 0 {
                x ^= d1;
            }
            if (mask & 2) != 0 {
                x ^= gf8.mul[2][d1 as usize];
            }
            if (mask & 4) != 0 {
                x ^= d2;
            }
            s ^= pow7[x as usize];
        }
        d3_gf8 ^= s;
    }

    let f8_cyc7: Vec<Vec<u8>> = (0..3)
        .map(|k| (0..7).map(|j| gf8.pow(2, (k * j) % 7)).collect())
        .collect();
    let f8_cyc7_class = schur_rank(&f8_cyc7, &f8_cyc7, &gf8);
    let f8_cyc7_frob = schur_rank(&f8_cyc7, &frob_rows(&f8_cyc7, &gf8), &gf8);

    let f9_d6 = vec![
        vec![1, 0, 0, 1, 4, 7],
        vec![0, 1, 0, 7, 8, 1],
        vec![0, 0, 1, 5, 6, 7],
    ];
    let f9_d6_class = schur_rank(&f9_d6, &f9_d6, &gf9);
    let f9_d6_frob = schur_rank(&f9_d6, &frob_rows(&f9_d6, &gf9), &gf9);

    let f9_cyc8: Vec<Vec<u8>> = (0..3)
        .map(|k| (0..8).map(|j| gf9.pow(4, (k * j) % 8)).collect())
        .collect();
    let f9_cyc8_class = schur_rank(&f9_cyc8, &f9_cyc8, &gf9);
    let f9_cyc8_frob = schur_rank(&f9_cyc8, &frob_rows(&f9_cyc8, &gf9), &gf9);

    // Pillar IV
    let a_set = [1usize, 4, 16, 21];
    let g4_neg = |x: usize| -> usize {
        ((4 - (x & 3)) & 3) | (((4 - ((x >> 2) & 3)) & 3) << 2) | (((4 - ((x >> 4) & 3)) & 3) << 4)
    };
    let neg_a = a_set.map(g4_neg);
    let pow2_mod5 = [1u8, 2, 4, 3];
    let mut chars = [[0u8; 64]; 64];
    for (gam, row) in chars.iter_mut().enumerate() {
        let (g0, g1, g2) = (gam & 3, (gam >> 2) & 3, (gam >> 4) & 3);
        for (x, cell) in row.iter_mut().enumerate() {
            let e = (g0 * (x & 3) + g1 * ((x >> 2) & 3) + g2 * ((x >> 4) & 3)) & 3;
            *cell = pow2_mod5[e];
        }
    }
    let dot5 = |u: usize, v: usize| -> usize {
        let acc: usize = chars[u]
            .iter()
            .zip(chars[v].iter())
            .map(|(&a, &b)| (a as usize) * (b as usize))
            .sum();
        acc % 5
    };
    let mut q3_logical_modes = 0usize;
    let mut q3_escaping = 0usize;
    for gam in 0..64 {
        if a_set.contains(&gam) || neg_a.contains(&gam) {
            continue;
        }
        q3_logical_modes += 1;
        let ng = g4_neg(gam);
        let orth_cx = a_set.iter().all(|&a| dot5(ng, a) == 0);
        let sel_ok = dot5(ng, gam) == 4 && (0..64).all(|d| d == gam || dot5(ng, d) == 0);
        let d3 = (2 * (dot5(0, 0) * dot5(ng, gam) + 2 * dot5(0, gam) * dot5(ng, 0))) % 5;
        if orth_cx && sel_ok && d3 != 0 {
            q3_escaping += 1;
        }
    }
    let q0 = dot5(0, 0);
    let q3_l4_nz = ((24 * q0 * q0) % 5) != 0;

    let mut prod_rows = Vec::new();
    for &a in &a_set {
        for g in 0..64 {
            if neg_a.contains(&g) {
                continue;
            }
            let r: Vec<u8> = (0..64)
                .map(|i| (((chars[a][i] as usize) * (chars[g][i] as usize)) % 5) as u8)
                .collect();
            prod_rows.push(r);
        }
    }
    let q3_1local_dim = 64 - matrix_rank(&prod_rows, &gf5);

    let hgp13_b: Vec<Vec<u8>> = vec![
        vec![1, 0, 0, 4, 0, 0, 0, 0, 0, 1, 0, 0, 0],
        vec![0, 1, 0, 0, 4, 0, 0, 0, 0, 4, 1, 0, 0],
        vec![0, 0, 1, 0, 0, 4, 0, 0, 0, 0, 4, 0, 0],
        vec![0, 0, 0, 1, 0, 0, 4, 0, 0, 0, 0, 1, 0],
        vec![0, 0, 0, 0, 1, 0, 0, 4, 0, 0, 0, 4, 1],
        vec![0, 0, 0, 0, 0, 1, 0, 0, 4, 0, 0, 0, 4],
        vec![1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ];
    let tau_vec = |u: &[u8], v: &[u8], w: &[u8]| -> Vec<u8> {
        let mut out = Vec::with_capacity(169);
        for i in 0..13 {
            out.push((((u[i] as usize) * (v[i] as usize) * (w[i] as usize)) % 5) as u8);
        }
        for i in 0..13 {
            for j in 0..13 {
                if i != j {
                    let val = 2
                        * ((u[i] as usize) * (v[i] as usize) * (w[j] as usize)
                            + (u[i] as usize) * (w[i] as usize) * (v[j] as usize)
                            + (v[i] as usize) * (w[i] as usize) * (u[j] as usize));
                    out.push((val % 5) as u8);
                }
            }
        }
        out
    };
    let mut span_rows = Vec::new();
    for p in 0..6 {
        for q in 0..7 {
            for r in q..7 {
                span_rows.push(tau_vec(&hgp13_b[p], &hgp13_b[q], &hgp13_b[r]));
            }
        }
    }
    let rk_cx = matrix_rank(&span_rows, &gf5);
    span_rows.push(tau_vec(&hgp13_b[6], &hgp13_b[6], &hgp13_b[6]));
    let hgp13_qdim = matrix_rank(&span_rows, &gf5) - rk_cx;

    // Pillar V
    let mon_masks = [3usize, 5, 6, 9, 10, 12, 7, 11, 13, 14, 15];
    let mut tt_masks = [0usize; 11];
    for k in 0..11 {
        let mut m = 0usize;
        for x in 0..16 {
            if (x & mon_masks[k]) == mon_masks[k] {
                m |= 1 << x;
            }
        }
        tt_masks[k] = m;
    }
    let agl_gens = [
        ([2usize, 1, 4, 8], 0usize),
        ([2, 4, 8, 1], 0),
        ([3, 2, 4, 8], 0),
        ([1, 2, 4, 8], 1),
        ([8, 1, 2, 4], 0),
    ];
    let tt_to_q = |tt: usize| -> usize {
        let mut anf = tt;
        anf ^= (anf & 0x5555) << 1;
        anf ^= (anf & 0x3333) << 2;
        anf ^= (anf & 0x0F0F) << 4;
        anf ^= (anf & 0x00FF) << 8;
        let mut q = 0usize;
        for (k, &m) in mon_masks.iter().enumerate() {
            if ((anf >> m) & 1) != 0 {
                q |= 1 << k;
            }
        }
        q
    };
    let q_to_tt = |q: usize| -> usize {
        let mut tt = 0usize;
        for (k, &tm) in tt_masks.iter().enumerate() {
            if ((q >> k) & 1) != 0 {
                tt ^= tm;
            }
        }
        tt
    };
    let mut gen_q_cols = [[0usize; 11]; 5];
    let mut gen_p_tbl = [[0usize; 16]; 5];
    for (gi, &(rows, b)) in agl_gens.iter().enumerate() {
        for (k, &tt_in) in tt_masks.iter().enumerate() {
            let mut tt_out = 0usize;
            for x in 0..16 {
                let y = (dot4(rows[0], x)
                    | (dot4(rows[1], x) << 1)
                    | (dot4(rows[2], x) << 2)
                    | (dot4(rows[3], x) << 3))
                    ^ b;
                if ((tt_in >> y) & 1) != 0 {
                    tt_out |= 1 << x;
                }
            }
            gen_q_cols[gi][k] = tt_to_q(tt_out);
        }
        for (p, slot) in gen_p_tbl[gi].iter_mut().enumerate() {
            let mut out = 0usize;
            for j in 0..4 {
                let mut bit = 0usize;
                for (i, &r) in rows.iter().enumerate() {
                    if ((r >> j) & 1) != 0 && ((p >> i) & 1) != 0 {
                        bit ^= 1;
                    }
                }
                if bit != 0 {
                    out |= 1 << j;
                }
            }
            *slot = out;
        }
    }
    let apply_q = |gi: usize, q: usize| -> usize {
        let mut out = 0usize;
        for (k, &col) in gen_q_cols[gi].iter().enumerate() {
            if ((q >> k) & 1) != 0 {
                out ^= col;
            }
        }
        out
    };

    let mut q_vis = vec![-1i32; 2048];
    let mut q_orbits = 0i32;
    for q0_i in 0..2048 {
        if q_vis[q0_i] != -1 {
            continue;
        }
        q_vis[q0_i] = q_orbits;
        let mut dq = VecDeque::from([q0_i]);
        while let Some(cur) = dq.pop_front() {
            for gi in 0..5 {
                let nxt = apply_q(gi, cur);
                if q_vis[nxt] == -1 {
                    q_vis[nxt] = q_orbits;
                    dq.push_back(nxt);
                }
            }
        }
        q_orbits += 1;
    }

    let mut pq_vis = vec![-1i32; 32768];
    let mut orbit_sizes: Vec<usize> = Vec::new();
    let mut orbit_reps: Vec<(usize, usize)> = Vec::new();
    for idx in 0..32768 {
        if pq_vis[idx] != -1 {
            continue;
        }
        let oid = orbit_sizes.len() as i32;
        pq_vis[idx] = oid;
        orbit_reps.push((idx >> 11, idx & 2047));
        let mut dq = VecDeque::from([idx]);
        let mut sz = 0usize;
        while let Some(cur) = dq.pop_front() {
            sz += 1;
            let (cp, cq) = (cur >> 11, cur & 2047);
            for (gi, p_row) in gen_p_tbl.iter().enumerate() {
                let np = p_row[cp];
                let nq = apply_q(gi, cq);
                let nidx = (np << 11) | nq;
                if pq_vis[nidx] == -1 {
                    pq_vis[nidx] = oid;
                    dq.push_back(nidx);
                }
            }
        }
        orbit_sizes.push(sz);
    }
    let orbit_sum: usize = orbit_sizes.iter().sum();

    let mut quartic_full14 = 0usize;
    for &(p, q) in &orbit_reps {
        if q < 1024 {
            continue;
        }
        let tt = q_to_tt(q);
        let mut derivs = Vec::with_capacity(15);
        for a in 1..16 {
            let pa = dot4(p, a);
            let e0 = ((tt >> a) & 1) ^ (tt & 1);
            let mut mask = 0usize;
            for x in 1..16 {
                let ex = ((tt >> (x ^ a)) & 1) ^ ((tt >> x) & 1) ^ (pa & dot4(p, x));
                if (ex ^ e0) != 0 {
                    mask |= 1 << (x - 1);
                }
            }
            derivs.push(mask);
        }
        if gf2_rank_int(&derivs) == 14 {
            quartic_full14 += 1;
        }
    }

    let e6_a = [6usize, 3, 61, 36, 10, 63];
    let e6_b = [34usize, 22, 8, 4, 2, 1];
    let mv6 = |cols: &[usize; 6], v: usize| -> usize {
        let mut out = 0usize;
        for (j, &c) in cols.iter().enumerate() {
            if ((v >> j) & 1) != 0 {
                out ^= c;
            }
        }
        out
    };
    let mm6 = |c1: &[usize; 6], c2: &[usize; 6]| -> [usize; 6] {
        std::array::from_fn(|j| mv6(c1, c2[j]))
    };
    let mat_order = |c: &[usize; 6]| -> usize {
        let id6 = [1usize, 2, 4, 8, 16, 32];
        let mut cur = *c;
        for k in 1..100 {
            if cur == id6 {
                return k;
            }
            cur = mm6(&cur, c);
        }
        panic!("Matrix order exceeded bound")
    };
    let symp6 = |x: usize, y: usize| -> usize {
        let mut s = 0usize;
        for i in 0..3 {
            s ^= ((x >> i) & 1) & ((y >> (i + 3)) & 1);
            s ^= ((x >> (i + 3)) & 1) & ((y >> i) & 1);
        }
        s
    };
    let e6_m = mm6(&e6_a, &mm6(&e6_b, &e6_b));
    let ord_a = mat_order(&e6_a);
    let ord_b = mat_order(&e6_b);
    let ord_m = mat_order(&e6_m);

    let mut lags: BTreeSet<u64> = BTreeSet::new();
    for v1 in 1..64usize {
        for v2 in (v1 + 1)..64 {
            if symp6(v1, v2) != 0 {
                continue;
            }
            let s12 = [0, v1, v2, v1 ^ v2];
            for v3 in (v2 + 1)..64 {
                if v3 == (v1 ^ v2) {
                    continue;
                }
                if symp6(v1, v3) == 0 && symp6(v2, v3) == 0 {
                    let mut mask = 0u64;
                    for &x in &s12 {
                        mask |= 1u64 << x;
                        mask |= 1u64 << (x ^ v3);
                    }
                    lags.insert(mask);
                }
            }
        }
    }
    let mut inv_lags = 0usize;
    for &lag in &lags {
        let mut ok = true;
        for x in 0..64 {
            if ((lag >> x) & 1) != 0
                && (((lag >> mv6(&e6_a, x)) & 1) == 0 || ((lag >> mv6(&e6_b, x)) & 1) == 0)
            {
                ok = false;
                break;
            }
        }
        if ok {
            inv_lags += 1;
        }
    }

    format!(
        "{{\"pillar1_hgp\":{{\"bb_1x1_n12_schur_rank\":{bb12_rank},\"hgp_rep3_13_1_3_dim_d\":{hgp13_dim_d},\"hgp_rep3_13_1_3_saturated\":{},\"hgp_rep3_13_1_3_schur_rank\":{hgp13_rank},\"lp_1x2_n15_schur_rank\":{lp15_rank},\"lp_2x3_n26_schur_rank\":{lp26_rank}}},\"pillar2_defect\":{{\"rs_10_1_3_gf11_dim_q3\":{dim_q3_10},\"rs_10_1_3_gf11_kappa3\":{},\"trivial_4_1_2_gf5_dim_q3\":{dim_q3_4},\"trivial_4_1_2_gf5_kappa3\":{}}},\"pillar3_prime_power\":{{\"gf8_12_4_2_classical_rank\":{f8_class_rank},\"gf8_12_4_2_css_transitions_checked\":{css_checked},\"gf8_12_4_2_css_violations\":{css_violations},\"gf8_12_4_2_diff3_nonzero\":{},\"gf8_12_4_2_frob2_rank\":{f8_frob_rank},\"gf8_cyc7_classical_rank\":{f8_cyc7_class},\"gf8_cyc7_frob2_rank\":{f8_cyc7_frob},\"gf9_cyc8_classical_rank\":{f9_cyc8_class},\"gf9_cyc8_frob3_rank\":{f9_cyc8_frob},\"gf9_d6_classical_rank\":{f9_d6_class},\"gf9_d6_frob3_rank\":{f9_d6_frob}}},\"pillar4_two_local\":{{\"hgp13_2local_cubic_quotient_dim\":{hgp13_qdim},\"q3_star_1local_quad_dim\":{q3_1local_dim},\"q3_star_level4_diff4_nonzero\":{},\"q3_star_logical_modes\":{q3_logical_modes},\"q3_star_modes_escaping_2local\":{q3_escaping}}},\"pillar5_galois\":{{\"agl42_orbit_count\":{},\"agl42_orbit_size_sum\":{orbit_sum},\"agl42_q_orbit_count\":{q_orbits},\"agl42_quartic_full_rank14_count\":{quartic_full14},\"e6_a_order\":{ord_a},\"e6_b_order\":{ord_b},\"e6_invariant_lagrangians\":{inv_lags},\"e6_m_order\":{ord_m},\"e6_total_lagrangians\":{}}}}}",
        hgp13_rank == 13,
        a3_10.len(),
        a3_4.len(),
        d3_gf8 != 0,
        q3_l4_nz,
        orbit_sizes.len(),
        lags.len()
    )
}

fn main() {
    println!("{}", compute_canonical_json());
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonical_json_matches_golden_values() {
        let j = compute_canonical_json();
        assert!(j.contains("\"hgp_rep3_13_1_3_schur_rank\":13"));
        assert!(j.contains("\"gf8_12_4_2_css_transitions_checked\":262144"));
        assert!(j.contains("\"gf8_12_4_2_css_violations\":0"));
        assert!(j.contains("\"q3_star_modes_escaping_2local\":56"));
        assert!(j.contains("\"agl42_orbit_count\":21"));
        assert!(j.contains("\"agl42_orbit_size_sum\":32768"));
        assert!(j.contains("\"e6_invariant_lagrangians\":0"));
        assert!(j.contains("\"e6_total_lagrangians\":135"));
    }

    #[test]
    fn field_inverses_exact() {
        for f in [FieldOps::gfp(5), FieldOps::gf8(), FieldOps::gf9(), FieldOps::gfp(11)] {
            for a in 1..f.q {
                let inv = f.inv[a] as usize;
                assert_eq!(f.mul[a][inv], 1);
            }
        }
    }
}
