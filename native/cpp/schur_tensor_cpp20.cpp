// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// Independent ISO C++20 exact algebraic verifier for Schur-Clifford Frontier (Pillars I-V).
// Zero floating-point arithmetic; emits canonical JSON matching C11+ASM, Rust, Zig, Python, Oracle.

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <deque>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace sc {

struct FieldOps {
    int q = 0;
    std::array<std::array<uint8_t, 16>, 16> add{};
    std::array<std::array<uint8_t, 16>, 16> sub{};
    std::array<std::array<uint8_t, 16>, 16> mul{};
    std::array<uint8_t, 16> inv{};
    std::array<uint8_t, 16> frob{};

    [[nodiscard]] uint8_t pow(uint8_t a, int e) const {
        uint8_t res = 1;
        uint8_t base = a;
        while (e > 0) {
            if (e & 1) {
                res = mul[res][base];
            }
            base = mul[base][base];
            e >>= 1;
        }
        return res;
    }
};

constexpr uint8_t gf8_mul_raw(uint8_t a, uint8_t b) {
    a &= 7U;
    b &= 7U;
    uint8_t acc = 0;
    for (int i = 0; i < 3; ++i) {
        if (b & 1U) {
            acc ^= a;
        }
        b >>= 1U;
        a = static_cast<uint8_t>(a << 1U);
        if (a & 8U) {
            a ^= 0x0BU;
        }
    }
    return static_cast<uint8_t>(acc & 7U);
}

constexpr FieldOps make_gfp(int p) {
    FieldOps f{};
    f.q = p;
    for (int a = 0; a < p; ++a) {
        f.frob[a] = static_cast<uint8_t>(a);
        for (int b = 0; b < p; ++b) {
            f.add[a][b] = static_cast<uint8_t>((a + b) % p);
            f.sub[a][b] = static_cast<uint8_t>((a - b + p) % p);
            f.mul[a][b] = static_cast<uint8_t>((a * b) % p);
            if (a > 0 && ((a * b) % p == 1)) {
                f.inv[a] = static_cast<uint8_t>(b);
            }
        }
    }
    return f;
}

constexpr FieldOps make_gf8() {
    FieldOps f{};
    f.q = 8;
    for (int a = 0; a < 8; ++a) {
        for (int b = 0; b < 8; ++b) {
            f.add[a][b] = static_cast<uint8_t>(a ^ b);
            f.sub[a][b] = static_cast<uint8_t>(a ^ b);
            f.mul[a][b] = gf8_mul_raw(static_cast<uint8_t>(a), static_cast<uint8_t>(b));
            if (a > 0 && f.mul[a][b] == 1) {
                f.inv[a] = static_cast<uint8_t>(b);
            }
        }
        f.frob[a] = f.mul[a][a];
    }
    return f;
}

constexpr FieldOps make_gf9() {
    FieldOps f{};
    f.q = 9;
    auto add9 = [](int x, int y) -> uint8_t {
        return static_cast<uint8_t>(((x % 3 + y % 3) % 3) + 3 * ((x / 3 + y / 3) % 3));
    };
    auto neg9 = [](int x) -> uint8_t {
        return static_cast<uint8_t>(((3 - x % 3) % 3) + 3 * ((3 - x / 3) % 3));
    };
    auto mul9 = [](int x, int y) -> uint8_t {
        int a1 = x % 3, b1 = x / 3;
        int a2 = y % 3, b2 = y / 3;
        return static_cast<uint8_t>(((a1 * a2 + 2 * b1 * b2) % 3) + 3 * ((a1 * b2 + b1 * a2) % 3));
    };
    for (int a = 0; a < 9; ++a) {
        for (int b = 0; b < 9; ++b) {
            f.add[a][b] = add9(a, b);
            f.sub[a][b] = add9(a, neg9(b));
            f.mul[a][b] = mul9(a, b);
            if (a > 0 && f.mul[a][b] == 1) {
                f.inv[a] = static_cast<uint8_t>(b);
            }
        }
        f.frob[a] = f.mul[a][f.mul[a][a]];
    }
    return f;
}

using Row = std::vector<uint8_t>;
using Mat = std::vector<Row>;

std::pair<Mat, std::vector<int>> rref(Mat m, const FieldOps& f) {
    if (m.empty()) {
        return {{}, {}};
    }
    const int rows = static_cast<int>(m.size());
    const int cols = static_cast<int>(m[0].size());
    std::vector<int> pivs;
    int r = 0;
    for (int c = 0; c < cols && r < rows; ++c) {
        int piv = -1;
        for (int i = r; i < rows; ++i) {
            if (m[i][c] != 0) {
                piv = i;
                break;
            }
        }
        if (piv == -1) {
            continue;
        }
        std::swap(m[r], m[piv]);
        const uint8_t invp = f.inv[m[r][c]];
        for (int j = 0; j < cols; ++j) {
            m[r][j] = f.mul[m[r][j]][invp];
        }
        for (int i = 0; i < rows; ++i) {
            if (i != r && m[i][c] != 0) {
                const uint8_t fac = m[i][c];
                for (int j = 0; j < cols; ++j) {
                    m[i][j] = f.sub[m[i][j]][f.mul[fac][m[r][j]]];
                }
            }
        }
        pivs.push_back(c);
        ++r;
    }
    m.resize(static_cast<size_t>(r));
    return {m, pivs};
}

int matrix_rank(const Mat& m, const FieldOps& f) {
    return static_cast<int>(rref(m, f).second.size());
}

Mat nullspace(const Mat& m, const FieldOps& f) {
    if (m.empty()) {
        return {};
    }
    const int cols = static_cast<int>(m[0].size());
    auto [red, pivs] = rref(m, f);
    std::vector<bool> is_piv(static_cast<size_t>(cols), false);
    for (int c : pivs) {
        is_piv[static_cast<size_t>(c)] = true;
    }
    Mat basis;
    for (int fc = 0; fc < cols; ++fc) {
        if (is_piv[static_cast<size_t>(fc)]) {
            continue;
        }
        Row vec(static_cast<size_t>(cols), 0);
        vec[static_cast<size_t>(fc)] = 1;
        for (size_t idx = 0; idx < pivs.size(); ++idx) {
            vec[static_cast<size_t>(pivs[idx])] = f.sub[0][red[idx][static_cast<size_t>(fc)]];
        }
        basis.push_back(std::move(vec));
    }
    return basis;
}

int schur_rank(const Mat& a, const Mat& b, const FieldOps& f) {
    Mat prods;
    prods.reserve(a.size() * b.size());
    const size_t n = a.empty() ? 0 : a[0].size();
    for (const auto& u : a) {
        for (const auto& v : b) {
            Row p(n);
            for (size_t i = 0; i < n; ++i) {
                p[i] = f.mul[u[i]][v[i]];
            }
            prods.push_back(std::move(p));
        }
    }
    return matrix_rank(prods, f);
}

Mat frob_rows(const Mat& m, const FieldOps& f) {
    Mat out = m;
    for (auto& r : out) {
        for (auto& x : r) {
            x = f.frob[x];
        }
    }
    return out;
}

Mat circulant(int L, const std::vector<int>& shifts, const std::vector<int>& coeffs, const FieldOps& f) {
    Mat m(static_cast<size_t>(L), Row(static_cast<size_t>(L), 0));
    for (size_t k = 0; k < shifts.size(); ++k) {
        uint8_t c = static_cast<uint8_t>((coeffs[k] % f.q + f.q) % f.q);
        for (int i = 0; i < L; ++i) {
            int j = (i + shifts[k]) % L;
            m[static_cast<size_t>(i)][static_cast<size_t>(j)] =
                f.add[m[static_cast<size_t>(i)][static_cast<size_t>(j)]][c];
        }
    }
    return m;
}

Mat neg_tr(const Mat& m, const FieldOps& f) {
    const size_t r = m.size(), c = m[0].size();
    Mat out(c, Row(r, 0));
    for (size_t i = 0; i < r; ++i) {
        for (size_t j = 0; j < c; ++j) {
            out[j][i] = f.sub[0][m[i][j]];
        }
    }
    return out;
}

int dot4(int a, int b) {
    return std::popcount(static_cast<unsigned>(a & b)) & 1;
}

int gf2_rank_int(const std::vector<int>& masks) {
    std::vector<int> basis;
    for (int v : masks) {
        int x = v;
        for (int b : basis) {
            if ((x ^ b) < x) {
                x ^= b;
            }
        }
        if (x != 0) {
            basis.push_back(x);
            std::sort(basis.begin(), basis.end(), std::greater<int>());
        }
    }
    return static_cast<int>(basis.size());
}

}  // namespace sc

int main(int argc, char** argv) {
    using namespace sc;
    (void)argc;
    (void)argv;

    constexpr FieldOps GF5 = make_gfp(5);
    constexpr FieldOps GF8 = make_gf8();
    constexpr FieldOps GF9 = make_gf9();
    constexpr FieldOps GF11 = make_gfp(11);

    // ---------- Pillar I ----------
    const Mat h_rep3 = {{1, 4, 0}, {0, 1, 4}};
    const Mat neg_ht = neg_tr(h_rep3, GF5);
    Mat hz13(6, Row(13, 0));
    for (int b = 0; b < 3; ++b) {
        for (int r = 0; r < 2; ++r) {
            for (int c = 0; c < 3; ++c) {
                hz13[static_cast<size_t>(b * 2 + r)][static_cast<size_t>(b * 3 + c)] =
                    h_rep3[static_cast<size_t>(r)][static_cast<size_t>(c)];
            }
            for (int c = 0; c < 2; ++c) {
                hz13[static_cast<size_t>(b * 2 + r)][static_cast<size_t>(9 + c * 2 + r)] =
                    neg_ht[static_cast<size_t>(b)][static_cast<size_t>(c)];
            }
        }
    }
    const Mat d13 = nullspace(hz13, GF5);
    const int hgp13_dim_d = static_cast<int>(d13.size());
    const int hgp13_rank = schur_rank(d13, d13, GF5);

    const Mat a0 = circulant(3, {0, 1}, {1, 1}, GF5);
    const Mat a1 = circulant(3, {0, 1}, {1, 2}, GF5);
    const Mat b0 = circulant(3, {0, 1}, {1, 1}, GF5);
    const Mat b1 = circulant(3, {0, 2}, {1, 1}, GF5);
    const Mat na0t = neg_tr(a0, GF5);
    const Mat na1t = neg_tr(a1, GF5);
    Mat hz15(6, Row(15, 0));
    for (int i = 0; i < 3; ++i) {
        for (int j = 0; j < 3; ++j) {
            hz15[static_cast<size_t>(i)][static_cast<size_t>(j)] = b0[static_cast<size_t>(i)][static_cast<size_t>(j)];
            hz15[static_cast<size_t>(i)][static_cast<size_t>(3 + j)] = b1[static_cast<size_t>(i)][static_cast<size_t>(j)];
            hz15[static_cast<size_t>(i)][static_cast<size_t>(12 + j)] = na0t[static_cast<size_t>(i)][static_cast<size_t>(j)];
            hz15[static_cast<size_t>(3 + i)][static_cast<size_t>(6 + j)] = b0[static_cast<size_t>(i)][static_cast<size_t>(j)];
            hz15[static_cast<size_t>(3 + i)][static_cast<size_t>(9 + j)] = b1[static_cast<size_t>(i)][static_cast<size_t>(j)];
            hz15[static_cast<size_t>(3 + i)][static_cast<size_t>(12 + j)] = na1t[static_cast<size_t>(i)][static_cast<size_t>(j)];
        }
    }
    const Mat d15 = nullspace(hz15, GF5);
    const int lp15_rank = schur_rank(d15, d15, GF5);

    const Mat id2 = circulant(2, {0}, {1}, GF5);
    const Mat p1 = circulant(2, {0, 1}, {1, 1}, GF5);
    const Mat p2 = circulant(2, {0, 1}, {1, 2}, GF5);
    const Mat z2(2, Row(2, 0));
    const std::array<std::array<Mat, 3>, 2> blk_a = {{{id2, p1, z2}, {z2, id2, p2}}};
    Mat hz26;
    for (int ro = 0; ro < 3; ++ro) {
        for (int ri = 0; ri < 2; ++ri) {
            for (int sr = 0; sr < 2; ++sr) {
                Row row;
                row.reserve(26);
                for (int co = 0; co < 3; ++co) {
                    for (int ci = 0; ci < 3; ++ci) {
                        const Mat& b = (ro == co) ? blk_a[static_cast<size_t>(ri)][static_cast<size_t>(ci)] : z2;
                        row.insert(row.end(), b[static_cast<size_t>(sr)].begin(), b[static_cast<size_t>(sr)].end());
                    }
                }
                for (int co = 0; co < 2; ++co) {
                    for (int ci = 0; ci < 2; ++ci) {
                        Mat b = (ri == ci) ? neg_tr(blk_a[static_cast<size_t>(co)][static_cast<size_t>(ro)], GF5) : z2;
                        row.insert(row.end(), b[static_cast<size_t>(sr)].begin(), b[static_cast<size_t>(sr)].end());
                    }
                }
                hz26.push_back(std::move(row));
            }
        }
    }
    const Mat d26 = nullspace(hz26, GF5);
    const int lp26_rank = schur_rank(d26, d26, GF5);

    const Mat bb_a = circulant(6, {0, 1, 2}, {1, 1, 2}, GF5);
    const Mat bb_b = circulant(6, {0, 1, 3}, {1, 1, 3}, GF5);
    const Mat bb_nat = neg_tr(bb_a, GF5);
    Mat hz12(6, Row(12, 0));
    for (int i = 0; i < 6; ++i) {
        for (int j = 0; j < 6; ++j) {
            hz12[static_cast<size_t>(i)][static_cast<size_t>(j)] = bb_b[static_cast<size_t>(i)][static_cast<size_t>(j)];
            hz12[static_cast<size_t>(i)][static_cast<size_t>(6 + j)] = bb_nat[static_cast<size_t>(i)][static_cast<size_t>(j)];
        }
    }
    const Mat d12 = nullspace(hz12, GF5);
    const int bb12_rank = schur_rank(d12, d12, GF5);

    // ---------- Pillar II ----------
    const Mat cx4 = {{1, 1, 1, 1}};
    const Mat d4 = {{1, 1, 0, 0}, {0, 0, 1, 1}};
    Mat triples4;
    for (const auto& c : cx4) {
        for (const auto& u : d4) {
            for (const auto& v : d4) {
                Row t(4);
                for (size_t i = 0; i < 4; ++i) {
                    t[i] = GF5.mul[c[i]][GF5.mul[u[i]][v[i]]];
                }
                triples4.push_back(std::move(t));
            }
        }
    }
    const Mat a3_4 = nullspace(triples4, GF5);
    Mat ev4;
    for (const auto& a : a3_4) {
        uint8_t s = 0;
        for (size_t i = 0; i < 4; ++i) {
            s = GF5.add[s][GF5.mul[a[i]][GF5.pow(d4[0][i], 3)]];
        }
        ev4.push_back({s});
    }
    const int dim_q3_4 = matrix_rank(ev4, GF5);

    Mat cx10(2, Row(10));
    Mat d10(3, Row(10));
    for (int i = 0; i < 10; ++i) {
        uint8_t x = static_cast<uint8_t>(i + 1);
        for (int deg = 0; deg < 2; ++deg) {
            cx10[static_cast<size_t>(deg)][static_cast<size_t>(i)] = GF11.pow(x, deg);
        }
        for (int deg = 0; deg < 3; ++deg) {
            d10[static_cast<size_t>(deg)][static_cast<size_t>(i)] = GF11.pow(x, deg);
        }
    }
    Mat triples10;
    for (const auto& c : cx10) {
        for (const auto& u : d10) {
            for (const auto& v : d10) {
                Row t(10);
                for (size_t i = 0; i < 10; ++i) {
                    t[i] = GF11.mul[c[i]][GF11.mul[u[i]][v[i]]];
                }
                triples10.push_back(std::move(t));
            }
        }
    }
    const Mat a3_10 = nullspace(triples10, GF11);
    Mat ev10;
    for (const auto& a : a3_10) {
        uint8_t s = 0;
        for (size_t i = 0; i < 10; ++i) {
            s = GF11.add[s][GF11.mul[a[i]][GF11.pow(d10[2][i], 3)]];
        }
        ev10.push_back({s});
    }
    const int dim_q3_10 = matrix_rank(ev10, GF11);

    // ---------- Pillar III ----------
    const Mat f8_12_d = {
        {1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1},
        {3, 1, 1, 2, 0, 3, 1, 1, 4, 0, 4, 2},
        {6, 7, 1, 2, 4, 3, 6, 1, 5, 0, 6, 1},
        {3, 6, 4, 0, 4, 4, 1, 3, 4, 0, 1, 6},
        {2, 4, 6, 3, 7, 0, 4, 4, 0, 5, 0, 1},
    };
    const int f8_class_rank = schur_rank(f8_12_d, f8_12_d, GF8);
    const int f8_frob_rank = schur_rank(f8_12_d, frob_rows(f8_12_d, GF8), GF8);
    std::array<uint8_t, 8> pow7{};
    for (int x = 0; x < 8; ++x) {
        pow7[static_cast<size_t>(x)] = GF8.pow(static_cast<uint8_t>(x), 7);
    }
    std::vector<std::array<uint8_t, 12>> codewords = {{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}};
    for (const auto& row : f8_12_d) {
        std::vector<std::array<uint8_t, 12>> next_cw;
        next_cw.reserve(codewords.size() * 8);
        for (int s = 0; s < 8; ++s) {
            std::array<uint8_t, 12> srow{};
            for (size_t i = 0; i < 12; ++i) {
                srow[i] = GF8.mul[static_cast<uint8_t>(s)][row[i]];
            }
            for (const auto& cw : codewords) {
                std::array<uint8_t, 12> nw{};
                for (size_t i = 0; i < 12; ++i) {
                    nw[i] = static_cast<uint8_t>(cw[i] ^ srow[i]);
                }
                next_cw.push_back(nw);
            }
        }
        codewords = std::move(next_cw);
    }
    int css_checked = 0;
    int css_violations = 0;
    for (const auto& cw : codewords) {
        uint8_t fr = 0;
        for (uint8_t x : cw) {
            fr ^= pow7[x];
        }
        for (uint8_t lam = 0; lam < 8; ++lam) {
            uint8_t frc = 0;
            for (uint8_t x : cw) {
                frc ^= pow7[x ^ lam];
            }
            if (frc != fr) {
                ++css_violations;
            }
            ++css_checked;
        }
    }
    uint8_t d3_gf8 = 0;
    for (int mask = 0; mask < 8; ++mask) {
        uint8_t val_sum = 0;
        for (size_t i = 0; i < 12; ++i) {
            uint8_t x = 0;
            if (mask & 1) {
                x ^= f8_12_d[1][i];
            }
            if (mask & 2) {
                x ^= GF8.mul[2][f8_12_d[1][i]];
            }
            if (mask & 4) {
                x ^= f8_12_d[2][i];
            }
            val_sum ^= pow7[x];
        }
        d3_gf8 ^= val_sum;
    }

    Mat f8_cyc7(3, Row(7));
    for (int k = 0; k < 3; ++k) {
        for (int j = 0; j < 7; ++j) {
            f8_cyc7[static_cast<size_t>(k)][static_cast<size_t>(j)] = GF8.pow(2, (k * j) % 7);
        }
    }
    const int f8_cyc7_class = schur_rank(f8_cyc7, f8_cyc7, GF8);
    const int f8_cyc7_frob = schur_rank(f8_cyc7, frob_rows(f8_cyc7, GF8), GF8);

    const Mat f9_d6 = {{1, 0, 0, 1, 4, 7}, {0, 1, 0, 7, 8, 1}, {0, 0, 1, 5, 6, 7}};
    const int f9_d6_class = schur_rank(f9_d6, f9_d6, GF9);
    const int f9_d6_frob = schur_rank(f9_d6, frob_rows(f9_d6, GF9), GF9);

    Mat f9_cyc8(3, Row(8));
    for (int k = 0; k < 3; ++k) {
        for (int j = 0; j < 8; ++j) {
            f9_cyc8[static_cast<size_t>(k)][static_cast<size_t>(j)] = GF9.pow(4, (k * j) % 8);
        }
    }
    const int f9_cyc8_class = schur_rank(f9_cyc8, f9_cyc8, GF9);
    const int f9_cyc8_frob = schur_rank(f9_cyc8, frob_rows(f9_cyc8, GF9), GF9);

    // ---------- Pillar IV ----------
    constexpr std::array<int, 4> a_set = {1, 4, 16, 21};
    auto g4_neg = [](int x) {
        return ((4 - (x & 3)) & 3) | (((4 - ((x >> 2) & 3)) & 3) << 2) |
               (((4 - ((x >> 4) & 3)) & 3) << 4);
    };
    std::array<int, 4> neg_a{};
    for (size_t k = 0; k < 4; ++k) {
        neg_a[k] = g4_neg(a_set[k]);
    }
    constexpr std::array<uint8_t, 4> pow2_mod5 = {1, 2, 4, 3};
    std::array<std::array<uint8_t, 64>, 64> chars{};
    for (int gam = 0; gam < 64; ++gam) {
        int g0 = gam & 3, g1 = (gam >> 2) & 3, g2 = (gam >> 4) & 3;
        for (int x = 0; x < 64; ++x) {
            int e = (g0 * (x & 3) + g1 * ((x >> 2) & 3) + g2 * ((x >> 4) & 3)) & 3;
            chars[static_cast<size_t>(gam)][static_cast<size_t>(x)] = pow2_mod5[static_cast<size_t>(e)];
        }
    }
    auto dot5 = [&](int u, int v) -> int {
        int acc = 0;
        for (size_t i = 0; i < 64; ++i) {
            acc += chars[static_cast<size_t>(u)][i] * chars[static_cast<size_t>(v)][i];
        }
        return acc % 5;
    };
    int q3_logical_modes = 0;
    int q3_escaping = 0;
    for (int gam = 0; gam < 64; ++gam) {
        bool excl = false;
        for (size_t k = 0; k < 4; ++k) {
            if (gam == a_set[k] || gam == neg_a[k]) {
                excl = true;
            }
        }
        if (excl) {
            continue;
        }
        ++q3_logical_modes;
        int ng = g4_neg(gam);
        bool orth_cx = true;
        for (int a : a_set) {
            if (dot5(ng, a) != 0) {
                orth_cx = false;
            }
        }
        bool sel_ok = (dot5(ng, gam) == 4);
        for (int d = 0; d < 64 && sel_ok; ++d) {
            if (d != gam && dot5(ng, d) != 0) {
                sel_ok = false;
            }
        }
        int d3 = (2 * (dot5(0, 0) * dot5(ng, gam) + 2 * dot5(0, gam) * dot5(ng, 0))) % 5;
        if (orth_cx && sel_ok && d3 != 0) {
            ++q3_escaping;
        }
    }
    const int q0 = dot5(0, 0);
    const bool q3_l4_nz = ((24 * q0 * q0) % 5) != 0;

    Mat prod_rows;
    for (int a : a_set) {
        for (int g = 0; g < 64; ++g) {
            bool is_neg = false;
            for (int na : neg_a) {
                if (g == na) {
                    is_neg = true;
                }
            }
            if (is_neg) {
                continue;
            }
            Row r(64);
            for (size_t i = 0; i < 64; ++i) {
                r[i] = static_cast<uint8_t>(
                    (chars[static_cast<size_t>(a)][i] * chars[static_cast<size_t>(g)][i]) % 5);
            }
            prod_rows.push_back(std::move(r));
        }
    }
    const int q3_1local_dim = 64 - matrix_rank(prod_rows, GF5);

    const Mat hgp13_b = {
        {1, 0, 0, 4, 0, 0, 0, 0, 0, 1, 0, 0, 0},
        {0, 1, 0, 0, 4, 0, 0, 0, 0, 4, 1, 0, 0},
        {0, 0, 1, 0, 0, 4, 0, 0, 0, 0, 4, 0, 0},
        {0, 0, 0, 1, 0, 0, 4, 0, 0, 0, 0, 1, 0},
        {0, 0, 0, 0, 1, 0, 0, 4, 0, 0, 0, 4, 1},
        {0, 0, 0, 0, 0, 1, 0, 0, 4, 0, 0, 0, 4},
        {1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
    };
    auto tau_vec = [](const Row& u, const Row& v, const Row& w) -> Row {
        Row out;
        out.reserve(169);
        for (size_t i = 0; i < 13; ++i) {
            out.push_back(static_cast<uint8_t>((u[i] * v[i] * w[i]) % 5));
        }
        for (size_t i = 0; i < 13; ++i) {
            for (size_t j = 0; j < 13; ++j) {
                if (i != j) {
                    int val = 2 * (u[i] * v[i] * w[j] + u[i] * w[i] * v[j] + v[i] * w[i] * u[j]);
                    out.push_back(static_cast<uint8_t>(val % 5));
                }
            }
        }
        return out;
    };
    Mat span_rows;
    for (size_t p = 0; p < 6; ++p) {
        for (size_t q = 0; q < 7; ++q) {
            for (size_t r = q; r < 7; ++r) {
                span_rows.push_back(tau_vec(hgp13_b[p], hgp13_b[q], hgp13_b[r]));
            }
        }
    }
    const int rk_cx = matrix_rank(span_rows, GF5);
    span_rows.push_back(tau_vec(hgp13_b[6], hgp13_b[6], hgp13_b[6]));
    const int hgp13_qdim = matrix_rank(span_rows, GF5) - rk_cx;

    // ---------- Pillar V ----------
    constexpr std::array<int, 11> mon_masks = {3, 5, 6, 9, 10, 12, 7, 11, 13, 14, 15};
    std::array<int, 11> tt_masks{};
    for (size_t k = 0; k < 11; ++k) {
        int m = 0;
        for (int x = 0; x < 16; ++x) {
            if ((x & mon_masks[k]) == mon_masks[k]) {
                m |= (1 << x);
            }
        }
        tt_masks[k] = m;
    }
    constexpr std::array<std::pair<std::array<int, 4>, int>, 5> agl_gens = {{
        {{2, 1, 4, 8}, 0},
        {{2, 4, 8, 1}, 0},
        {{3, 2, 4, 8}, 0},
        {{1, 2, 4, 8}, 1},
        {{8, 1, 2, 4}, 0},
    }};
    auto tt_to_q = [&](int tt) {
        int anf = tt;
        anf ^= (anf & 0x5555) << 1;
        anf ^= (anf & 0x3333) << 2;
        anf ^= (anf & 0x0F0F) << 4;
        anf ^= (anf & 0x00FF) << 8;
        int q = 0;
        for (size_t k = 0; k < 11; ++k) {
            if ((anf >> mon_masks[k]) & 1) {
                q |= (1 << k);
            }
        }
        return q;
    };
    auto q_to_tt = [&](int q) {
        int tt = 0;
        for (size_t k = 0; k < 11; ++k) {
            if ((q >> k) & 1) {
                tt ^= tt_masks[k];
            }
        }
        return tt;
    };
    std::array<std::array<int, 11>, 5> gen_q_cols{};
    std::array<std::array<int, 16>, 5> gen_p_tbl{};
    for (size_t gi = 0; gi < 5; ++gi) {
        const auto& rows = agl_gens[gi].first;
        const int b = agl_gens[gi].second;
        for (size_t k = 0; k < 11; ++k) {
            int tt_in = tt_masks[k];
            int tt_out = 0;
            for (int x = 0; x < 16; ++x) {
                int y = (dot4(rows[0], x) | (dot4(rows[1], x) << 1) |
                         (dot4(rows[2], x) << 2) | (dot4(rows[3], x) << 3)) ^ b;
                if ((tt_in >> y) & 1) {
                    tt_out |= (1 << x);
                }
            }
            gen_q_cols[gi][k] = tt_to_q(tt_out);
        }
        for (int p = 0; p < 16; ++p) {
            int out = 0;
            for (int j = 0; j < 4; ++j) {
                int bit = 0;
                for (int i = 0; i < 4; ++i) {
                    if (((rows[static_cast<size_t>(i)] >> j) & 1) && ((p >> i) & 1)) {
                        bit ^= 1;
                    }
                }
                if (bit) {
                    out |= (1 << j);
                }
            }
            gen_p_tbl[gi][static_cast<size_t>(p)] = out;
        }
    }
    auto apply_q = [&](size_t gi, int q) {
        int out = 0;
        for (size_t k = 0; k < 11; ++k) {
            if ((q >> k) & 1) {
                out ^= gen_q_cols[gi][k];
            }
        }
        return out;
    };

    std::vector<int> q_vis(2048, -1);
    int q_orbits = 0;
    for (int q0_i = 0; q0_i < 2048; ++q0_i) {
        if (q_vis[static_cast<size_t>(q0_i)] != -1) {
            continue;
        }
        q_vis[static_cast<size_t>(q0_i)] = q_orbits++;
        std::deque<int> dq = {q0_i};
        while (!dq.empty()) {
            int cur = dq.front();
            dq.pop_front();
            for (size_t gi = 0; gi < 5; ++gi) {
                int nxt = apply_q(gi, cur);
                if (q_vis[static_cast<size_t>(nxt)] == -1) {
                    q_vis[static_cast<size_t>(nxt)] = q_vis[static_cast<size_t>(q0_i)];
                    dq.push_back(nxt);
                }
            }
        }
    }

    std::vector<int> pq_vis(32768, -1);
    std::vector<int> orbit_sizes;
    std::vector<std::pair<int, int>> orbit_reps;
    for (int idx = 0; idx < 32768; ++idx) {
        if (pq_vis[static_cast<size_t>(idx)] != -1) {
            continue;
        }
        int oid = static_cast<int>(orbit_sizes.size());
        pq_vis[static_cast<size_t>(idx)] = oid;
        orbit_reps.emplace_back(idx >> 11, idx & 2047);
        std::deque<int> dq = {idx};
        int sz = 0;
        while (!dq.empty()) {
            int cur = dq.front();
            dq.pop_front();
            ++sz;
            int cp = cur >> 11, cq = cur & 2047;
            for (size_t gi = 0; gi < 5; ++gi) {
                int np = gen_p_tbl[gi][static_cast<size_t>(cp)];
                int nq = apply_q(gi, cq);
                int nidx = (np << 11) | nq;
                if (pq_vis[static_cast<size_t>(nidx)] == -1) {
                    pq_vis[static_cast<size_t>(nidx)] = oid;
                    dq.push_back(nidx);
                }
            }
        }
        orbit_sizes.push_back(sz);
    }
    int orbit_sum = 0;
    for (int s : orbit_sizes) {
        orbit_sum += s;
    }

    int quartic_full14 = 0;
    for (auto [p, q] : orbit_reps) {
        if (q < 1024) {
            continue;
        }
        int tt = q_to_tt(q);
        std::vector<int> derivs;
        for (int a = 1; a < 16; ++a) {
            int pa = dot4(p, a);
            int e0 = ((tt >> a) & 1) ^ (tt & 1);
            int mask = 0;
            for (int x = 1; x < 16; ++x) {
                int ex = ((tt >> (x ^ a)) & 1) ^ ((tt >> x) & 1) ^ (pa & dot4(p, x));
                if (ex ^ e0) {
                    mask |= (1 << (x - 1));
                }
            }
            derivs.push_back(mask);
        }
        if (gf2_rank_int(derivs) == 14) {
            ++quartic_full14;
        }
    }

    constexpr std::array<int, 6> e6_a = {6, 3, 61, 36, 10, 63};
    constexpr std::array<int, 6> e6_b = {34, 22, 8, 4, 2, 1};
    auto mv6 = [](const std::array<int, 6>& cols, int v) {
        int out = 0;
        for (size_t j = 0; j < 6; ++j) {
            if ((v >> j) & 1) {
                out ^= cols[j];
            }
        }
        return out;
    };
    auto mm6 = [&](const std::array<int, 6>& c1, const std::array<int, 6>& c2) {
        std::array<int, 6> out{};
        for (size_t j = 0; j < 6; ++j) {
            out[j] = mv6(c1, c2[j]);
        }
        return out;
    };
    auto mat_order = [&](const std::array<int, 6>& c) {
        constexpr std::array<int, 6> id6 = {1, 2, 4, 8, 16, 32};
        auto cur = c;
        for (int k = 1; k < 100; ++k) {
            if (cur == id6) {
                return k;
            }
            cur = mm6(cur, c);
        }
        throw std::runtime_error("Matrix order exceeded bound");
    };
    auto symp6 = [](int x, int y) {
        int s = 0;
        for (int i = 0; i < 3; ++i) {
            s ^= ((x >> i) & 1) & ((y >> (i + 3)) & 1);
            s ^= ((x >> (i + 3)) & 1) & ((y >> i) & 1);
        }
        return s;
    };
    const auto e6_m = mm6(e6_a, mm6(e6_b, e6_b));
    const int ord_a = mat_order(e6_a);
    const int ord_b = mat_order(e6_b);
    const int ord_m = mat_order(e6_m);

    std::set<uint64_t> lags;
    for (int v1 = 1; v1 < 64; ++v1) {
        for (int v2 = v1 + 1; v2 < 64; ++v2) {
            if (symp6(v1, v2) != 0) {
                continue;
            }
            const std::array<int, 4> s12 = {0, v1, v2, v1 ^ v2};
            for (int v3 = v2 + 1; v3 < 64; ++v3) {
                if (v3 == (v1 ^ v2)) {
                    continue;
                }
                if (symp6(v1, v3) == 0 && symp6(v2, v3) == 0) {
                    uint64_t mask = 0;
                    for (int x : s12) {
                        mask |= (1ULL << x);
                        mask |= (1ULL << (x ^ v3));
                    }
                    lags.insert(mask);
                }
            }
        }
    }
    int inv_lags = 0;
    for (uint64_t lag : lags) {
        bool ok = true;
        for (int x = 0; x < 64 && ok; ++x) {
            if ((lag >> x) & 1ULL) {
                if (!((lag >> mv6(e6_a, x)) & 1ULL) || !((lag >> mv6(e6_b, x)) & 1ULL)) {
                    ok = false;
                }
            }
        }
        if (ok) {
            ++inv_lags;
        }
    }

    std::cout
        << "{\"pillar1_hgp\":{"
        << "\"bb_1x1_n12_schur_rank\":" << bb12_rank
        << ",\"hgp_rep3_13_1_3_dim_d\":" << hgp13_dim_d
        << ",\"hgp_rep3_13_1_3_saturated\":" << (hgp13_rank == 13 ? "true" : "false")
        << ",\"hgp_rep3_13_1_3_schur_rank\":" << hgp13_rank
        << ",\"lp_1x2_n15_schur_rank\":" << lp15_rank
        << ",\"lp_2x3_n26_schur_rank\":" << lp26_rank
        << "},\"pillar2_defect\":{"
        << "\"rs_10_1_3_gf11_dim_q3\":" << dim_q3_10
        << ",\"rs_10_1_3_gf11_kappa3\":" << a3_10.size()
        << ",\"trivial_4_1_2_gf5_dim_q3\":" << dim_q3_4
        << ",\"trivial_4_1_2_gf5_kappa3\":" << a3_4.size()
        << "},\"pillar3_prime_power\":{"
        << "\"gf8_12_4_2_classical_rank\":" << f8_class_rank
        << ",\"gf8_12_4_2_css_transitions_checked\":" << css_checked
        << ",\"gf8_12_4_2_css_violations\":" << css_violations
        << ",\"gf8_12_4_2_diff3_nonzero\":" << (d3_gf8 != 0 ? "true" : "false")
        << ",\"gf8_12_4_2_frob2_rank\":" << f8_frob_rank
        << ",\"gf8_cyc7_classical_rank\":" << f8_cyc7_class
        << ",\"gf8_cyc7_frob2_rank\":" << f8_cyc7_frob
        << ",\"gf9_cyc8_classical_rank\":" << f9_cyc8_class
        << ",\"gf9_cyc8_frob3_rank\":" << f9_cyc8_frob
        << ",\"gf9_d6_classical_rank\":" << f9_d6_class
        << ",\"gf9_d6_frob3_rank\":" << f9_d6_frob
        << "},\"pillar4_two_local\":{"
        << "\"hgp13_2local_cubic_quotient_dim\":" << hgp13_qdim
        << ",\"q3_star_1local_quad_dim\":" << q3_1local_dim
        << ",\"q3_star_level4_diff4_nonzero\":" << (q3_l4_nz ? "true" : "false")
        << ",\"q3_star_logical_modes\":" << q3_logical_modes
        << ",\"q3_star_modes_escaping_2local\":" << q3_escaping
        << "},\"pillar5_galois\":{"
        << "\"agl42_orbit_count\":" << orbit_sizes.size()
        << ",\"agl42_orbit_size_sum\":" << orbit_sum
        << ",\"agl42_q_orbit_count\":" << q_orbits
        << ",\"agl42_quartic_full_rank14_count\":" << quartic_full14
        << ",\"e6_a_order\":" << ord_a
        << ",\"e6_b_order\":" << ord_b
        << ",\"e6_invariant_lagrangians\":" << inv_lags
        << ",\"e6_m_order\":" << ord_m
        << ",\"e6_total_lagrangians\":" << lags.size()
        << "}}\n";
    return 0;
}
