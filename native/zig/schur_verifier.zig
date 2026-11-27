// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// Independent Zig 0.17.0 exact algebraic verifier for Schur-Clifford Frontier (Pillars I-V).
// Zero floating-point arithmetic; emits canonical JSON matching C11+ASM, C++20, Rust, Python, Oracle.

const std = @import("std");

const FieldOps = struct {
    q: usize,
    add: [16][16]u8,
    sub: [16][16]u8,
    mul: [16][16]u8,
    inv: [16]u8,
    frob: [16]u8,

    fn gfp(p: usize) FieldOps {
        var f: FieldOps = std.mem.zeroes(FieldOps);
        f.q = p;
        for (0..p) |a| {
            f.frob[a] = @intCast(a);
            for (0..p) |b| {
                f.add[a][b] = @intCast((a + b) % p);
                f.sub[a][b] = @intCast((a + p - b) % p);
                f.mul[a][b] = @intCast((a * b) % p);
                if (a > 0 and (a * b) % p == 1) {
                    f.inv[a] = @intCast(b);
                }
            }
        }
        return f;
    }

    fn gf8() FieldOps {
        var f: FieldOps = std.mem.zeroes(FieldOps);
        f.q = 8;
        for (0..8) |a| {
            for (0..8) |b| {
                f.add[a][b] = @intCast(a ^ b);
                f.sub[a][b] = @intCast(a ^ b);
                var aa: u8 = @intCast(a);
                var bb: u8 = @intCast(b);
                var acc: u8 = 0;
                for (0..3) |_| {
                    if ((bb & 1) != 0) acc ^= aa;
                    bb >>= 1;
                    aa <<= 1;
                    if ((aa & 8) != 0) aa ^= 0x0B;
                }
                f.mul[a][b] = acc & 7;
                if (a > 0 and f.mul[a][b] == 1) {
                    f.inv[a] = @intCast(b);
                }
            }
            f.frob[a] = f.mul[a][a];
        }
        return f;
    }

    fn gf9() FieldOps {
        var f: FieldOps = std.mem.zeroes(FieldOps);
        f.q = 9;
        for (0..9) |a| {
            for (0..9) |b| {
                const a1 = a % 3;
                const b1 = a / 3;
                const a2 = b % 3;
                const b2 = b / 3;
                f.add[a][b] = @intCast(((a1 + a2) % 3) + 3 * ((b1 + b2) % 3));
                const nb_a = (3 - a2) % 3;
                const nb_b = (3 - b2) % 3;
                f.sub[a][b] = @intCast(((a1 + nb_a) % 3) + 3 * ((b1 + nb_b) % 3));
                f.mul[a][b] = @intCast(((a1 * a2 + 2 * b1 * b2) % 3) + 3 * ((a1 * b2 + b1 * a2) % 3));
                if (a > 0 and f.mul[a][b] == 1) {
                    f.inv[a] = @intCast(b);
                }
            }
            const a2 = f.mul[a][a];
            f.frob[a] = f.mul[a][a2];
        }
        return f;
    }

    fn pow(self: *const FieldOps, a: u8, e_in: usize) u8 {
        var res: u8 = 1;
        var base: u8 = a;
        var e: usize = e_in;
        while (e > 0) : (e >>= 1) {
            if ((e & 1) != 0) res = self.mul[res][base];
            base = self.mul[base][base];
        }
        return res;
    }
};

fn matRref(f: *const FieldOps, rows: usize, cols: usize, m: []u8, pivs_out: []usize) usize {
    var r: usize = 0;
    for (0..cols) |c| {
        if (r == rows) break;
        var piv: ?usize = null;
        for (r..rows) |i| {
            if (m[i * cols + c] != 0) {
                piv = i;
                break;
            }
        }
        const p = piv orelse continue;
        if (p != r) {
            for (0..cols) |j| {
                const tmp = m[r * cols + j];
                m[r * cols + j] = m[p * cols + j];
                m[p * cols + j] = tmp;
            }
        }
        const invp = f.inv[m[r * cols + c]];
        for (0..cols) |j| {
            m[r * cols + j] = f.mul[m[r * cols + j]][invp];
        }
        for (0..rows) |i| {
            if (i != r and m[i * cols + c] != 0) {
                const fac = m[i * cols + c];
                for (0..cols) |j| {
                    m[i * cols + j] = f.sub[m[i * cols + j]][f.mul[fac][m[r * cols + j]]];
                }
            }
        }
        pivs_out[r] = c;
        r += 1;
    }
    return r;
}

fn matRankAlloc(alloc: std.mem.Allocator, f: *const FieldOps, rows: usize, cols: usize, src: []const u8) !usize {
    const buf = try alloc.dupe(u8, src);
    defer alloc.free(buf);
    const pivs = try alloc.alloc(usize, @min(rows, cols));
    defer alloc.free(pivs);
    return matRref(f, rows, cols, buf, pivs);
}

fn matNullspaceAlloc(alloc: std.mem.Allocator, f: *const FieldOps, rows: usize, cols: usize, src: []const u8) !struct { dim: usize, data: []u8 } {
    const buf = try alloc.dupe(u8, src);
    defer alloc.free(buf);
    const pivs = try alloc.alloc(usize, @min(rows, cols));
    defer alloc.free(pivs);
    const rk = matRref(f, rows, cols, buf, pivs);
    const is_piv = try alloc.alloc(bool, cols);
    defer alloc.free(is_piv);
    @memset(is_piv, false);
    for (0..rk) |i| is_piv[pivs[i]] = true;
    const dim = cols - rk;
    const out = try alloc.alloc(u8, dim * cols);
    @memset(out, 0);
    var k: usize = 0;
    for (0..cols) |fc| {
        if (is_piv[fc]) continue;
        out[k * cols + fc] = 1;
        for (0..rk) |idx| {
            out[k * cols + pivs[idx]] = f.sub[0][buf[idx * cols + fc]];
        }
        k += 1;
    }
    return .{ .dim = dim, .data = out };
}

fn schurRankAlloc(alloc: std.mem.Allocator, f: *const FieldOps, ra: usize, a: []const u8, rb: usize, b: []const u8, cols: usize) !usize {
    const prods = try alloc.alloc(u8, ra * rb * cols);
    defer alloc.free(prods);
    var idx: usize = 0;
    for (0..ra) |i| {
        for (0..rb) |j| {
            for (0..cols) |c| {
                prods[idx * cols + c] = f.mul[a[i * cols + c]][b[j * cols + c]];
            }
            idx += 1;
        }
    }
    return matRankAlloc(alloc, f, ra * rb, cols, prods);
}

fn makeCirculant(f: *const FieldOps, l: usize, shifts: []const usize, coeffs: []const usize, out: []u8) void {
    @memset(out, 0);
    for (shifts, coeffs) |s, c| {
        const cm: u8 = @intCast(c % f.q);
        for (0..l) |i| {
            const j = (i + s) % l;
            out[i * l + j] = f.add[out[i * l + j]][cm];
        }
    }
}

fn dot4(a: usize, b: usize) usize {
    return @popCount(a & b) & 1;
}

fn gf2Rank15(masks: [15]usize) usize {
    var basis: [15]usize = @splat(0);
    var len: usize = 0;
    for (masks) |v| {
        var x = v;
        for (0..len) |i| {
            if ((x ^ basis[i]) < x) x ^= basis[i];
        }
        if (x != 0) {
            basis[len] = x;
            len += 1;
            var j = len - 1;
            while (j > 0 and basis[j] > basis[j - 1]) : (j -= 1) {
                const t = basis[j];
                basis[j] = basis[j - 1];
                basis[j - 1] = t;
            }
        }
    }
    return len;
}

const Results = struct {
    bb12_rank: usize,
    hgp13_dim_d: usize,
    hgp13_rank: usize,
    lp15_rank: usize,
    lp26_rank: usize,
    rs10_dim_q3: usize,
    rs10_kappa3: usize,
    triv4_dim_q3: usize,
    triv4_kappa3: usize,
    f8_class_rank: usize,
    f8_css_checked: usize,
    f8_css_violations: usize,
    f8_diff3_nz: bool,
    f8_frob_rank: usize,
    f8_cyc7_class: usize,
    f8_cyc7_frob: usize,
    f9_cyc8_class: usize,
    f9_cyc8_frob: usize,
    f9_d6_class: usize,
    f9_d6_frob: usize,
    hgp13_qdim: usize,
    q3_1local_dim: usize,
    q3_l4_nz: bool,
    q3_logical_modes: usize,
    q3_escaping: usize,
    agl_orbits: usize,
    agl_orbit_sum: usize,
    agl_q_orbits: usize,
    agl_quartic_full14: usize,
    e6_ord_a: usize,
    e6_ord_b: usize,
    e6_inv_lags: usize,
    e6_ord_m: usize,
    e6_total_lags: usize,
};

fn computeAll(alloc: std.mem.Allocator) !Results {
    const gf5 = FieldOps.gfp(5);
    const gf8 = FieldOps.gf8();
    const gf9 = FieldOps.gf9();
    const gf11 = FieldOps.gfp(11);

    // Pillar I: HGP13
    const h_rep3 = [_][3]u8{ .{ 1, 4, 0 }, .{ 0, 1, 4 } };
    var hz13: [6 * 13]u8 = @splat(0);
    for (0..3) |b| {
        for (0..2) |r| {
            for (0..3) |c| hz13[(b * 2 + r) * 13 + b * 3 + c] = h_rep3[r][c];
            for (0..2) |c| hz13[(b * 2 + r) * 13 + 9 + c * 2 + r] = gf5.sub[0][h_rep3[c][b]];
        }
    }
    const d13 = try matNullspaceAlloc(alloc, &gf5, 6, 13, &hz13);
    defer alloc.free(d13.data);
    const hgp13_rank = try schurRankAlloc(alloc, &gf5, d13.dim, d13.data, d13.dim, d13.data, 13);

    // LP15
    var a0: [9]u8 = @splat(0);
    var a1: [9]u8 = @splat(0);
    var b0: [9]u8 = @splat(0);
    var b1: [9]u8 = @splat(0);
    makeCirculant(&gf5, 3, &.{ 0, 1 }, &.{ 1, 1 }, &a0);
    makeCirculant(&gf5, 3, &.{ 0, 1 }, &.{ 1, 2 }, &a1);
    makeCirculant(&gf5, 3, &.{ 0, 1 }, &.{ 1, 1 }, &b0);
    makeCirculant(&gf5, 3, &.{ 0, 2 }, &.{ 1, 1 }, &b1);
    var hz15: [6 * 15]u8 = @splat(0);
    for (0..3) |i| {
        for (0..3) |j| {
            hz15[i * 15 + j] = b0[i * 3 + j];
            hz15[i * 15 + 3 + j] = b1[i * 3 + j];
            hz15[i * 15 + 12 + j] = gf5.sub[0][a0[j * 3 + i]];
            hz15[(3 + i) * 15 + 6 + j] = b0[i * 3 + j];
            hz15[(3 + i) * 15 + 9 + j] = b1[i * 3 + j];
            hz15[(3 + i) * 15 + 12 + j] = gf5.sub[0][a1[j * 3 + i]];
        }
    }
    const d15 = try matNullspaceAlloc(alloc, &gf5, 6, 15, &hz15);
    defer alloc.free(d15.data);
    const lp15_rank = try schurRankAlloc(alloc, &gf5, d15.dim, d15.data, d15.dim, d15.data, 15);

    // LP26
    var id2: [4]u8 = @splat(0);
    var p1: [4]u8 = @splat(0);
    var p2: [4]u8 = @splat(0);
    const z2: [4]u8 = @splat(0);
    makeCirculant(&gf5, 2, &.{0}, &.{1}, &id2);
    makeCirculant(&gf5, 2, &.{ 0, 1 }, &.{ 1, 1 }, &p1);
    makeCirculant(&gf5, 2, &.{ 0, 1 }, &.{ 1, 2 }, &p2);
    const blk_a = [2][3][4]u8{ .{ id2, p1, z2 }, .{ z2, id2, p2 } };
    var hz26: [12 * 26]u8 = @splat(0);
    var r26: usize = 0;
    for (0..3) |ro| {
        for (0..2) |ri| {
            for (0..2) |sr| {
                var col: usize = 0;
                for (0..3) |co| {
                    for (0..3) |ci| {
                        const b = if (ro == co) blk_a[ri][ci] else z2;
                        hz26[r26 * 26 + col] = b[sr * 2];
                        hz26[r26 * 26 + col + 1] = b[sr * 2 + 1];
                        col += 2;
                    }
                }
                for (0..2) |co| {
                    for (0..2) |ci| {
                        if (ri == ci) {
                            const src_b = blk_a[co][ro];
                            hz26[r26 * 26 + col] = gf5.sub[0][src_b[sr]];
                            hz26[r26 * 26 + col + 1] = gf5.sub[0][src_b[2 + sr]];
                        }
                        col += 2;
                    }
                }
                r26 += 1;
            }
        }
    }
    const d26 = try matNullspaceAlloc(alloc, &gf5, 12, 26, &hz26);
    defer alloc.free(d26.data);
    const lp26_rank = try schurRankAlloc(alloc, &gf5, d26.dim, d26.data, d26.dim, d26.data, 26);

    // BB12
    var bb_a: [36]u8 = @splat(0);
    var bb_b: [36]u8 = @splat(0);
    makeCirculant(&gf5, 6, &.{ 0, 1, 2 }, &.{ 1, 1, 2 }, &bb_a);
    makeCirculant(&gf5, 6, &.{ 0, 1, 3 }, &.{ 1, 1, 3 }, &bb_b);
    var hz12: [6 * 12]u8 = @splat(0);
    for (0..6) |i| {
        for (0..6) |j| {
            hz12[i * 12 + j] = bb_b[i * 6 + j];
            hz12[i * 12 + 6 + j] = gf5.sub[0][bb_a[j * 6 + i]];
        }
    }
    const d12 = try matNullspaceAlloc(alloc, &gf5, 6, 12, &hz12);
    defer alloc.free(d12.data);
    const bb12_rank = try schurRankAlloc(alloc, &gf5, d12.dim, d12.data, d12.dim, d12.data, 12);

    // Pillar II
    const cx4 = [_][4]u8{.{ 1, 1, 1, 1 }};
    const d4 = [_][4]u8{ .{ 1, 1, 0, 0 }, .{ 0, 0, 1, 1 } };
    var triples4: [4 * 4]u8 = @splat(0);
    var t4_idx: usize = 0;
    for (cx4) |c| {
        for (d4) |u| {
            for (d4) |v| {
                for (0..4) |i| triples4[t4_idx * 4 + i] = gf5.mul[c[i]][gf5.mul[u[i]][v[i]]];
                t4_idx += 1;
            }
        }
    }
    const a3_4 = try matNullspaceAlloc(alloc, &gf5, 4, 4, &triples4);
    defer alloc.free(a3_4.data);
    var ev4 = try alloc.alloc(u8, a3_4.dim);
    defer alloc.free(ev4);
    for (0..a3_4.dim) |k| {
        var s: u8 = 0;
        for (0..4) |i| s = gf5.add[s][gf5.mul[a3_4.data[k * 4 + i]][gf5.pow(d4[0][i], 3)]];
        ev4[k] = s;
    }
    const triv4_dim_q3 = try matRankAlloc(alloc, &gf5, a3_4.dim, 1, ev4);

    var cx10: [2][10]u8 = undefined;
    var d10: [3][10]u8 = undefined;
    for (0..10) |i| {
        const x: u8 = @intCast(i + 1);
        for (0..2) |deg| cx10[deg][i] = gf11.pow(x, deg);
        for (0..3) |deg| d10[deg][i] = gf11.pow(x, deg);
    }
    var triples10: [18 * 10]u8 = @splat(0);
    var t10_idx: usize = 0;
    for (cx10) |c| {
        for (d10) |u| {
            for (d10) |v| {
                for (0..10) |i| triples10[t10_idx * 10 + i] = gf11.mul[c[i]][gf11.mul[u[i]][v[i]]];
                t10_idx += 1;
            }
        }
    }
    const a3_10 = try matNullspaceAlloc(alloc, &gf11, 18, 10, &triples10);
    defer alloc.free(a3_10.data);
    var ev10 = try alloc.alloc(u8, a3_10.dim);
    defer alloc.free(ev10);
    for (0..a3_10.dim) |k| {
        var s: u8 = 0;
        for (0..10) |i| s = gf11.add[s][gf11.mul[a3_10.data[k * 10 + i]][gf11.pow(d10[2][i], 3)]];
        ev10[k] = s;
    }
    const rs10_dim_q3 = try matRankAlloc(alloc, &gf11, a3_10.dim, 1, ev10);

    // Pillar III
    const f8_12_d = [_]u8{
        1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
        3, 1, 1, 2, 0, 3, 1, 1, 4, 0, 4, 2,
        6, 7, 1, 2, 4, 3, 6, 1, 5, 0, 6, 1,
        3, 6, 4, 0, 4, 4, 1, 3, 4, 0, 1, 6,
        2, 4, 6, 3, 7, 0, 4, 4, 0, 5, 0, 1,
    };
    var f8_12_df: [60]u8 = undefined;
    for (0..60) |i| f8_12_df[i] = gf8.frob[f8_12_d[i]];
    const f8_class_rank = try schurRankAlloc(alloc, &gf8, 5, &f8_12_d, 5, &f8_12_d, 12);
    const f8_frob_rank = try schurRankAlloc(alloc, &gf8, 5, &f8_12_d, 5, &f8_12_df, 12);

    var pow7: [8]u8 = undefined;
    for (0..8) |x| pow7[x] = gf8.pow(@intCast(x), 7);

    var css_checked: usize = 0;
    var css_violations: usize = 0;
    for (0..32768) |idx| {
        const c0 = idx & 7;
        const c1 = (idx >> 3) & 7;
        const c2 = (idx >> 6) & 7;
        const c3 = (idx >> 9) & 7;
        const c4 = (idx >> 12) & 7;
        var cw: [12]u8 = undefined;
        var fr: u8 = 0;
        for (0..12) |i| {
            const x = gf8.mul[c0][f8_12_d[i]] ^
                gf8.mul[c1][f8_12_d[12 + i]] ^
                gf8.mul[c2][f8_12_d[24 + i]] ^
                gf8.mul[c3][f8_12_d[36 + i]] ^
                gf8.mul[c4][f8_12_d[48 + i]];
            cw[i] = x;
            fr ^= pow7[x];
        }
        for (0..8) |lam| {
            var frc: u8 = 0;
            for (cw) |x| frc ^= pow7[x ^ @as(u8, @intCast(lam))];
            if (frc != fr) css_violations += 1;
            css_checked += 1;
        }
    }
    var d3_gf8: u8 = 0;
    for (0..8) |mask| {
        var s: u8 = 0;
        for (0..12) |i| {
            var x: u8 = 0;
            if ((mask & 1) != 0) x ^= f8_12_d[12 + i];
            if ((mask & 2) != 0) x ^= gf8.mul[2][f8_12_d[12 + i]];
            if ((mask & 4) != 0) x ^= f8_12_d[24 + i];
            s ^= pow7[x];
        }
        d3_gf8 ^= s;
    }

    var f8_cyc7: [21]u8 = undefined;
    var f8_cyc7_f: [21]u8 = undefined;
    for (0..3) |k| {
        for (0..7) |j| {
            const val = gf8.pow(2, (k * j) % 7);
            f8_cyc7[k * 7 + j] = val;
            f8_cyc7_f[k * 7 + j] = gf8.frob[val];
        }
    }
    const f8_cyc7_class = try schurRankAlloc(alloc, &gf8, 3, &f8_cyc7, 3, &f8_cyc7, 7);
    const f8_cyc7_frob = try schurRankAlloc(alloc, &gf8, 3, &f8_cyc7, 3, &f8_cyc7_f, 7);

    const f9_d6 = [_]u8{ 1, 0, 0, 1, 4, 7, 0, 1, 0, 7, 8, 1, 0, 0, 1, 5, 6, 7 };
    var f9_d6_f: [18]u8 = undefined;
    for (0..18) |i| f9_d6_f[i] = gf9.frob[f9_d6[i]];
    const f9_d6_class = try schurRankAlloc(alloc, &gf9, 3, &f9_d6, 3, &f9_d6, 6);
    const f9_d6_frob = try schurRankAlloc(alloc, &gf9, 3, &f9_d6, 3, &f9_d6_f, 6);

    var f9_cyc8: [24]u8 = undefined;
    var f9_cyc8_f: [24]u8 = undefined;
    for (0..3) |k| {
        for (0..8) |j| {
            const val = gf9.pow(4, (k * j) % 8);
            f9_cyc8[k * 8 + j] = val;
            f9_cyc8_f[k * 8 + j] = gf9.frob[val];
        }
    }
    const f9_cyc8_class = try schurRankAlloc(alloc, &gf9, 3, &f9_cyc8, 3, &f9_cyc8, 8);
    const f9_cyc8_frob = try schurRankAlloc(alloc, &gf9, 3, &f9_cyc8, 3, &f9_cyc8_f, 8);

    // Pillar IV
    const a_set = [4]usize{ 1, 4, 16, 21 };
    const neg_a = [4]usize{ 3, 12, 48, 63 };
    const pow2_mod5 = [4]u8{ 1, 2, 4, 3 };
    var chars: [64][64]u8 = undefined;
    for (0..64) |gam| {
        const g0 = gam & 3;
        const g1 = (gam >> 2) & 3;
        const g2 = (gam >> 4) & 3;
        for (0..64) |x| {
            const e = (g0 * (x & 3) + g1 * ((x >> 2) & 3) + g2 * ((x >> 4) & 3)) & 3;
            chars[gam][x] = pow2_mod5[e];
        }
    }
    const dot5 = struct {
        fn call(ch: *const [64][64]u8, u: usize, v: usize) usize {
            var acc: usize = 0;
            for (0..64) |i| acc += @as(usize, ch[u][i]) * @as(usize, ch[v][i]);
            return acc % 5;
        }
    }.call;

    var q3_logical_modes: usize = 0;
    var q3_escaping: usize = 0;
    for (0..64) |gam| {
        var excl = false;
        for (0..4) |k| {
            if (gam == a_set[k] or gam == neg_a[k]) excl = true;
        }
        if (excl) continue;
        q3_logical_modes += 1;
        const ng = ((4 - (gam & 3)) & 3) | (((4 - ((gam >> 2) & 3)) & 3) << 2) | (((4 - ((gam >> 4) & 3)) & 3) << 4);
        var orth_cx = true;
        for (a_set) |a| {
            if (dot5(&chars, ng, a) != 0) orth_cx = false;
        }
        var sel_ok = dot5(&chars, ng, gam) == 4;
        for (0..64) |d| {
            if (d != gam and dot5(&chars, ng, d) != 0) sel_ok = false;
        }
        const d3 = (2 * (dot5(&chars, 0, 0) * dot5(&chars, ng, gam) + 2 * dot5(&chars, 0, gam) * dot5(&chars, ng, 0))) % 5;
        if (orth_cx and sel_ok and d3 != 0) q3_escaping += 1;
    }
    const q0 = dot5(&chars, 0, 0);
    const q3_l4_nz = ((24 * q0 * q0) % 5) != 0;

    const prod_rows = try alloc.alloc(u8, 240 * 64);
    defer alloc.free(prod_rows);
    var pr_idx: usize = 0;
    for (a_set) |a| {
        for (0..64) |g| {
            var is_neg = false;
            for (neg_a) |na| {
                if (g == na) is_neg = true;
            }
            if (is_neg) continue;
            for (0..64) |i| {
                prod_rows[pr_idx * 64 + i] = @intCast((@as(usize, chars[a][i]) * @as(usize, chars[g][i])) % 5);
            }
            pr_idx += 1;
        }
    }
    const q3_1local_dim = 64 - try matRankAlloc(alloc, &gf5, pr_idx, 64, prod_rows);

    const hgp13_b = [7][13]u8{
        .{ 1, 0, 0, 4, 0, 0, 0, 0, 0, 1, 0, 0, 0 },
        .{ 0, 1, 0, 0, 4, 0, 0, 0, 0, 4, 1, 0, 0 },
        .{ 0, 0, 1, 0, 0, 4, 0, 0, 0, 0, 4, 0, 0 },
        .{ 0, 0, 0, 1, 0, 0, 4, 0, 0, 0, 0, 1, 0 },
        .{ 0, 0, 0, 0, 1, 0, 0, 4, 0, 0, 0, 4, 1 },
        .{ 0, 0, 0, 0, 0, 1, 0, 0, 4, 0, 0, 0, 4 },
        .{ 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 },
    };
    const fillTau = struct {
        fn call(u: [13]u8, v: [13]u8, w: [13]u8, dst: []u8) void {
            var pos: usize = 0;
            for (0..13) |i| {
                dst[pos] = @intCast((@as(usize, u[i]) * @as(usize, v[i]) * @as(usize, w[i])) % 5);
                pos += 1;
            }
            for (0..13) |i| {
                for (0..13) |j| {
                    if (i != j) {
                        const val = 2 * (@as(usize, u[i]) * @as(usize, v[i]) * @as(usize, w[j]) +
                            @as(usize, u[i]) * @as(usize, w[i]) * @as(usize, v[j]) +
                            @as(usize, v[i]) * @as(usize, w[i]) * @as(usize, u[j]));
                        dst[pos] = @intCast(val % 5);
                        pos += 1;
                    }
                }
            }
        }
    }.call;
    const span_rows = try alloc.alloc(u8, 169 * 169);
    defer alloc.free(span_rows);
    var sr_cnt: usize = 0;
    for (0..6) |p| {
        for (0..7) |q| {
            for (q..7) |r| {
                fillTau(hgp13_b[p], hgp13_b[q], hgp13_b[r], span_rows[sr_cnt * 169 .. (sr_cnt + 1) * 169]);
                sr_cnt += 1;
            }
        }
    }
    const rk_cx = try matRankAlloc(alloc, &gf5, sr_cnt, 169, span_rows[0 .. sr_cnt * 169]);
    fillTau(hgp13_b[6], hgp13_b[6], hgp13_b[6], span_rows[sr_cnt * 169 .. (sr_cnt + 1) * 169]);
    const hgp13_qdim = (try matRankAlloc(alloc, &gf5, sr_cnt + 1, 169, span_rows[0 .. (sr_cnt + 1) * 169])) - rk_cx;

    // Pillar V
    const mon_masks = [11]usize{ 3, 5, 6, 9, 10, 12, 7, 11, 13, 14, 15 };
    var tt_masks: [11]usize = undefined;
    for (0..11) |k| {
        var m: usize = 0;
        for (0..16) |x| {
            if ((x & mon_masks[k]) == mon_masks[k]) m |= (@as(usize, 1) << @intCast(x));
        }
        tt_masks[k] = m;
    }
    const agl_rows = [5][4]usize{
        .{ 2, 1, 4, 8 },
        .{ 2, 4, 8, 1 },
        .{ 3, 2, 4, 8 },
        .{ 1, 2, 4, 8 },
        .{ 8, 1, 2, 4 },
    };
    const agl_b = [5]usize{ 0, 0, 0, 1, 0 };
    var gen_q_cols: [5][11]usize = undefined;
    var gen_p_tbl: [5][16]usize = undefined;
    for (0..5) |gi| {
        for (0..11) |k| {
            const tt_in = tt_masks[k];
            var tt_out: usize = 0;
            for (0..16) |x| {
                const y = (dot4(agl_rows[gi][0], x) |
                    (dot4(agl_rows[gi][1], x) << 1) |
                    (dot4(agl_rows[gi][2], x) << 2) |
                    (dot4(agl_rows[gi][3], x) << 3)) ^ agl_b[gi];
                if (((tt_in >> @intCast(y)) & 1) != 0) tt_out |= (@as(usize, 1) << @intCast(x));
            }
            var anf = tt_out;
            anf ^= (anf & 0x5555) << 1;
            anf ^= (anf & 0x3333) << 2;
            anf ^= (anf & 0x0F0F) << 4;
            anf ^= (anf & 0x00FF) << 8;
            var q: usize = 0;
            for (0..11) |m_idx| {
                if (((anf >> @intCast(mon_masks[m_idx])) & 1) != 0) q |= (@as(usize, 1) << @intCast(m_idx));
            }
            gen_q_cols[gi][k] = q;
        }
        for (0..16) |p| {
            var out: usize = 0;
            for (0..4) |j| {
                var bit: usize = 0;
                for (0..4) |i| {
                    if ((((agl_rows[gi][i] >> @intCast(j)) & 1) != 0) and (((p >> @intCast(i)) & 1) != 0)) {
                        bit ^= 1;
                    }
                }
                if (bit != 0) out |= (@as(usize, 1) << @intCast(j));
            }
            gen_p_tbl[gi][p] = out;
        }
    }

    var q_vis: [2048]i32 = @splat(-1);
    var q_queue: [2048]usize = @splat(0);
    var q_orbits: usize = 0;
    for (0..2048) |q0_i| {
        if (q_vis[q0_i] != -1) continue;
        q_vis[q0_i] = @intCast(q_orbits);
        var head: usize = 0;
        var tail: usize = 0;
        q_queue[tail] = q0_i;
        tail += 1;
        while (head < tail) : (head += 1) {
            const cur = q_queue[head];
            for (0..5) |gi| {
                var nxt: usize = 0;
                for (0..11) |k| {
                    if (((cur >> @intCast(k)) & 1) != 0) nxt ^= gen_q_cols[gi][k];
                }
                if (q_vis[nxt] == -1) {
                    q_vis[nxt] = @intCast(q_orbits);
                    q_queue[tail] = nxt;
                    tail += 1;
                }
            }
        }
        q_orbits += 1;
    }

    const pq_vis = try alloc.alloc(i32, 32768);
    defer alloc.free(pq_vis);
    @memset(pq_vis, -1);
    const pq_queue = try alloc.alloc(usize, 32768);
    defer alloc.free(pq_queue);
    var orbit_reps_p: [64]usize = @splat(0);
    var orbit_reps_q: [64]usize = @splat(0);
    var agl_orbits: usize = 0;
    var agl_orbit_sum: usize = 0;
    for (0..32768) |idx| {
        if (pq_vis[idx] != -1) continue;
        const oid: i32 = @intCast(agl_orbits);
        pq_vis[idx] = oid;
        orbit_reps_p[agl_orbits] = idx >> 11;
        orbit_reps_q[agl_orbits] = idx & 2047;
        var head: usize = 0;
        var tail: usize = 0;
        pq_queue[tail] = idx;
        tail += 1;
        var sz: usize = 0;
        while (head < tail) : (head += 1) {
            const cur = pq_queue[head];
            sz += 1;
            const cp = cur >> 11;
            const cq = cur & 2047;
            for (0..5) |gi| {
                const np = gen_p_tbl[gi][cp];
                var nq: usize = 0;
                for (0..11) |k| {
                    if (((cq >> @intCast(k)) & 1) != 0) nq ^= gen_q_cols[gi][k];
                }
                const nidx = (np << 11) | nq;
                if (pq_vis[nidx] == -1) {
                    pq_vis[nidx] = oid;
                    pq_queue[tail] = nidx;
                    tail += 1;
                }
            }
        }
        agl_orbit_sum += sz;
        agl_orbits += 1;
    }

    var agl_quartic_full14: usize = 0;
    for (0..agl_orbits) |oid| {
        const p = orbit_reps_p[oid];
        const q = orbit_reps_q[oid];
        if (q < 1024) continue;
        var tt: usize = 0;
        for (0..11) |k| {
            if (((q >> @intCast(k)) & 1) != 0) tt ^= tt_masks[k];
        }
        var derivs: [15]usize = undefined;
        for (1..16) |a| {
            const pa = dot4(p, a);
            const e0 = ((tt >> @intCast(a)) & 1) ^ (tt & 1);
            var mask: usize = 0;
            for (1..16) |x| {
                const ex = ((tt >> @intCast(x ^ a)) & 1) ^ ((tt >> @intCast(x)) & 1) ^ (pa & dot4(p, x));
                if ((ex ^ e0) != 0) mask |= (@as(usize, 1) << @intCast(x - 1));
            }
            derivs[a - 1] = mask;
        }
        if (gf2Rank15(derivs) == 14) agl_quartic_full14 += 1;
    }

    const e6_a = [6]usize{ 6, 3, 61, 36, 10, 63 };
    const e6_b = [6]usize{ 34, 22, 8, 4, 2, 1 };
    const mv6 = struct {
        fn call(cols: [6]usize, v: usize) usize {
            var out: usize = 0;
            for (0..6) |j| {
                if (((v >> @intCast(j)) & 1) != 0) out ^= cols[j];
            }
            return out;
        }
    }.call;
    const mm6 = struct {
        fn call(c1: [6]usize, c2: [6]usize) [6]usize {
            var out: [6]usize = undefined;
            for (0..6) |j| out[j] = mv6(c1, c2[j]);
            return out;
        }
    }.call;
    const matOrd = struct {
        fn call(c: [6]usize) usize {
            const id6 = [6]usize{ 1, 2, 4, 8, 16, 32 };
            var cur = c;
            for (1..100) |k| {
                if (std.mem.eql(usize, &cur, &id6)) return k;
                cur = mm6(cur, c);
            }
            unreachable;
        }
    }.call;
    const symp6 = struct {
        fn call(x: usize, y: usize) usize {
            var s: usize = 0;
            for (0..3) |i| {
                s ^= ((x >> @intCast(i)) & 1) & ((y >> @intCast(i + 3)) & 1);
                s ^= ((x >> @intCast(i + 3)) & 1) & ((y >> @intCast(i)) & 1);
            }
            return s;
        }
    }.call;

    const e6_m = mm6(e6_a, mm6(e6_b, e6_b));
    const e6_ord_a = matOrd(e6_a);
    const e6_ord_b = matOrd(e6_b);
    const e6_ord_m = matOrd(e6_m);

    var lag_set = std.AutoHashMap(u64, void).init(alloc);
    defer lag_set.deinit();
    for (1..64) |v1| {
        for (v1 + 1..64) |v2| {
            if (symp6(v1, v2) != 0) continue;
            const s12 = [4]usize{ 0, v1, v2, v1 ^ v2 };
            for (v2 + 1..64) |v3| {
                if (v3 == (v1 ^ v2)) continue;
                if (symp6(v1, v3) == 0 and symp6(v2, v3) == 0) {
                    var mask: u64 = 0;
                    for (s12) |x| {
                        mask |= (@as(u64, 1) << @intCast(x));
                        mask |= (@as(u64, 1) << @intCast(x ^ v3));
                    }
                    try lag_set.put(mask, {});
                }
            }
        }
    }
    var e6_inv_lags: usize = 0;
    var it = lag_set.keyIterator();
    while (it.next()) |lag_ptr| {
        const lag = lag_ptr.*;
        var ok = true;
        for (0..64) |x| {
            if (((lag >> @intCast(x)) & 1) != 0) {
                if (((lag >> @intCast(mv6(e6_a, x))) & 1) == 0 or
                    ((lag >> @intCast(mv6(e6_b, x))) & 1) == 0)
                {
                    ok = false;
                    break;
                }
            }
        }
        if (ok) e6_inv_lags += 1;
    }

    return .{
        .bb12_rank = bb12_rank,
        .hgp13_dim_d = d13.dim,
        .hgp13_rank = hgp13_rank,
        .lp15_rank = lp15_rank,
        .lp26_rank = lp26_rank,
        .rs10_dim_q3 = rs10_dim_q3,
        .rs10_kappa3 = a3_10.dim,
        .triv4_dim_q3 = triv4_dim_q3,
        .triv4_kappa3 = a3_4.dim,
        .f8_class_rank = f8_class_rank,
        .f8_css_checked = css_checked,
        .f8_css_violations = css_violations,
        .f8_diff3_nz = d3_gf8 != 0,
        .f8_frob_rank = f8_frob_rank,
        .f8_cyc7_class = f8_cyc7_class,
        .f8_cyc7_frob = f8_cyc7_frob,
        .f9_cyc8_class = f9_cyc8_class,
        .f9_cyc8_frob = f9_cyc8_frob,
        .f9_d6_class = f9_d6_class,
        .f9_d6_frob = f9_d6_frob,
        .hgp13_qdim = hgp13_qdim,
        .q3_1local_dim = q3_1local_dim,
        .q3_l4_nz = q3_l4_nz,
        .q3_logical_modes = q3_logical_modes,
        .q3_escaping = q3_escaping,
        .agl_orbits = agl_orbits,
        .agl_orbit_sum = agl_orbit_sum,
        .agl_q_orbits = q_orbits,
        .agl_quartic_full14 = agl_quartic_full14,
        .e6_ord_a = e6_ord_a,
        .e6_ord_b = e6_ord_b,
        .e6_inv_lags = e6_inv_lags,
        .e6_ord_m = e6_ord_m,
        .e6_total_lags = lag_set.count(),
    };
}

pub fn main(init: std.process.Init) !void {
    const r = try computeAll(init.gpa);
    var buf: [4096]u8 = undefined;
    var w = std.Io.File.stdout().writer(init.io, &buf);
    try w.interface.print(
        "{{\"pillar1_hgp\":{{\"bb_1x1_n12_schur_rank\":{d},\"hgp_rep3_13_1_3_dim_d\":{d},\"hgp_rep3_13_1_3_saturated\":{s},\"hgp_rep3_13_1_3_schur_rank\":{d},\"lp_1x2_n15_schur_rank\":{d},\"lp_2x3_n26_schur_rank\":{d}}},\"pillar2_defect\":{{\"rs_10_1_3_gf11_dim_q3\":{d},\"rs_10_1_3_gf11_kappa3\":{d},\"trivial_4_1_2_gf5_dim_q3\":{d},\"trivial_4_1_2_gf5_kappa3\":{d}}},\"pillar3_prime_power\":{{\"gf8_12_4_2_classical_rank\":{d},\"gf8_12_4_2_css_transitions_checked\":{d},\"gf8_12_4_2_css_violations\":{d},\"gf8_12_4_2_diff3_nonzero\":{s},\"gf8_12_4_2_frob2_rank\":{d},\"gf8_cyc7_classical_rank\":{d},\"gf8_cyc7_frob2_rank\":{d},\"gf9_cyc8_classical_rank\":{d},\"gf9_cyc8_frob3_rank\":{d},\"gf9_d6_classical_rank\":{d},\"gf9_d6_frob3_rank\":{d}}},",
        .{
            r.bb12_rank,
            r.hgp13_dim_d,
            if (r.hgp13_rank == 13) "true" else "false",
            r.hgp13_rank,
            r.lp15_rank,
            r.lp26_rank,
            r.rs10_dim_q3,
            r.rs10_kappa3,
            r.triv4_dim_q3,
            r.triv4_kappa3,
            r.f8_class_rank,
            r.f8_css_checked,
            r.f8_css_violations,
            if (r.f8_diff3_nz) "true" else "false",
            r.f8_frob_rank,
            r.f8_cyc7_class,
            r.f8_cyc7_frob,
            r.f9_cyc8_class,
            r.f9_cyc8_frob,
            r.f9_d6_class,
            r.f9_d6_frob,
        },
    );
    try w.interface.print(
        "\"pillar4_two_local\":{{\"hgp13_2local_cubic_quotient_dim\":{d},\"q3_star_1local_quad_dim\":{d},\"q3_star_level4_diff4_nonzero\":{s},\"q3_star_logical_modes\":{d},\"q3_star_modes_escaping_2local\":{d}}},\"pillar5_galois\":{{\"agl42_orbit_count\":{d},\"agl42_orbit_size_sum\":{d},\"agl42_q_orbit_count\":{d},\"agl42_quartic_full_rank14_count\":{d},\"e6_a_order\":{d},\"e6_b_order\":{d},\"e6_invariant_lagrangians\":{d},\"e6_m_order\":{d},\"e6_total_lagrangians\":{d}}}}}\n",
        .{
            r.hgp13_qdim,
            r.q3_1local_dim,
            if (r.q3_l4_nz) "true" else "false",
            r.q3_logical_modes,
            r.q3_escaping,
            r.agl_orbits,
            r.agl_orbit_sum,
            r.agl_q_orbits,
            r.agl_quartic_full14,
            r.e6_ord_a,
            r.e6_ord_b,
            r.e6_inv_lags,
            r.e6_ord_m,
            r.e6_total_lags,
        },
    );
    try w.interface.flush();
}

test "all five pillars match exact certificates" {
    const r = try computeAll(std.testing.allocator);
    try std.testing.expectEqual(@as(usize, 13), r.hgp13_rank);
    try std.testing.expectEqual(@as(usize, 262144), r.f8_css_checked);
    try std.testing.expectEqual(@as(usize, 0), r.f8_css_violations);
    try std.testing.expect(r.f8_diff3_nz);
    try std.testing.expectEqual(@as(usize, 56), r.q3_escaping);
    try std.testing.expectEqual(@as(usize, 21), r.agl_orbits);
    try std.testing.expectEqual(@as(usize, 32768), r.agl_orbit_sum);
    try std.testing.expectEqual(@as(usize, 135), r.e6_total_lags);
    try std.testing.expectEqual(@as(usize, 0), r.e6_inv_lags);
}
