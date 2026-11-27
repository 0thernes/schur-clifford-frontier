/* SPDX-License-Identifier: Apache-2.0 */
/* Copyright (c) 2026 Alexander Stephen Donahue */
/*
 * ISO C11 exact algebraic verifier for the Schur-Clifford Frontier (Pillars I-V).
 * Links with native/asm/gf8_schur_kernel.asm when compiled with -DUSE_NASM_ASM,
 * with a bit-identical portable C11 fallback for non-x86_64 platforms.
 *
 * Emits canonical deterministic JSON verified bit-for-bit against Python,
 * independent naive oracle, C++20, safe Rust, and Zig 0.17.
 */

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef USE_NASM_ASM
extern uint8_t gf8_mul_asm(uint8_t a, uint8_t b);
extern uint8_t gf8_sq_asm(uint8_t a);
extern uint8_t gf8_pow7_asm(uint8_t a);
extern uint16_t anf16_xor_deriv_asm(uint16_t truth_table, uint8_t shift_a);
#endif

static uint8_t gf8_mul_c(uint8_t a, uint8_t b) {
    a &= 7U;
    b &= 7U;
    uint8_t acc = 0U;
    for (int i = 0; i < 3; ++i) {
        if (b & 1U) {
            acc ^= a;
        }
        b >>= 1U;
        a <<= 1U;
        if (a & 8U) {
            a ^= 0x0BU;
        }
    }
    return (uint8_t)(acc & 7U);
}

static uint8_t gf8_sq_c(uint8_t a) {
    return gf8_mul_c(a, a);
}

static uint8_t gf8_pow7_c(uint8_t a) {
    uint8_t a2 = gf8_sq_c(a);
    uint8_t a3 = gf8_mul_c(a, a2);
    uint8_t a4 = gf8_sq_c(a2);
    return gf8_mul_c(a3, a4);
}

static uint16_t anf16_xor_deriv_c(uint16_t tt, uint8_t shift_a) {
    uint16_t out = 0U;
    uint8_t a = (uint8_t)(shift_a & 15U);
    for (uint8_t x = 0U; x < 16U; ++x) {
        uint16_t b0 = (uint16_t)((tt >> x) & 1U);
        uint16_t b1 = (uint16_t)((tt >> (x ^ a)) & 1U);
        if ((b0 ^ b1) != 0U) {
            out |= (uint16_t)(1U << x);
        }
    }
    return out;
}

static uint8_t gf8_mul(uint8_t a, uint8_t b) {
#ifdef USE_NASM_ASM
    return gf8_mul_asm(a, b);
#else
    return gf8_mul_c(a, b);
#endif
}

static uint8_t gf8_sq(uint8_t a) {
#ifdef USE_NASM_ASM
    return gf8_sq_asm(a);
#else
    return gf8_sq_c(a);
#endif
}

static uint8_t gf8_pow7(uint8_t a) {
#ifdef USE_NASM_ASM
    return gf8_pow7_asm(a);
#else
    return gf8_pow7_c(a);
#endif
}

static uint16_t anf16_xor_deriv(uint16_t tt, uint8_t shift_a) {
#ifdef USE_NASM_ASM
    return anf16_xor_deriv_asm(tt, shift_a);
#else
    return anf16_xor_deriv_c(tt, shift_a);
#endif
}

typedef struct {
    int q;
    uint8_t add[16][16];
    uint8_t sub[16][16];
    uint8_t mul[16][16];
    uint8_t inv[16];
    uint8_t frob[16];
} Field;

static Field make_gfp(int p) {
    Field f;
    memset(&f, 0, sizeof(f));
    f.q = p;
    for (int a = 0; a < p; ++a) {
        f.frob[a] = (uint8_t)a;
        for (int b = 0; b < p; ++b) {
            f.add[a][b] = (uint8_t)((a + b) % p);
            f.sub[a][b] = (uint8_t)((a - b + p) % p);
            f.mul[a][b] = (uint8_t)((a * b) % p);
            if (a > 0 && ((a * b) % p) == 1) {
                f.inv[a] = (uint8_t)b;
            }
        }
    }
    return f;
}

static Field make_gf8(void) {
    Field f;
    memset(&f, 0, sizeof(f));
    f.q = 8;
    for (int a = 0; a < 8; ++a) {
        f.frob[a] = gf8_sq((uint8_t)a);
        for (int b = 0; b < 8; ++b) {
            f.add[a][b] = (uint8_t)(a ^ b);
            f.sub[a][b] = (uint8_t)(a ^ b);
            f.mul[a][b] = gf8_mul((uint8_t)a, (uint8_t)b);
            if (a > 0 && f.mul[a][b] == 1U) {
                f.inv[a] = (uint8_t)b;
            }
        }
    }
    return f;
}

static Field make_gf9(void) {
    Field f;
    memset(&f, 0, sizeof(f));
    f.q = 9;
    for (int x = 0; x < 9; ++x) {
        int a1 = x % 3;
        int b1 = x / 3;
        for (int y = 0; y < 9; ++y) {
            int a2 = y % 3;
            int b2 = y / 3;
            f.add[x][y] = (uint8_t)(((a1 + a2) % 3) + 3 * ((b1 + b2) % 3));
            f.sub[x][y] = (uint8_t)(((a1 - a2 + 3) % 3) + 3 * ((b1 - b2 + 3) % 3));
            f.mul[x][y] = (uint8_t)(((a1 * a2 + 2 * b1 * b2) % 3) + 3 * ((a1 * b2 + b1 * a2) % 3));
            if (x > 0 && f.mul[x][y] == 1U) {
                f.inv[x] = (uint8_t)y;
            }
        }
    }
    for (int x = 0; x < 9; ++x) {
        f.frob[x] = f.mul[x][f.mul[x][x]];
    }
    return f;
}

static uint8_t fpow(const Field *f, uint8_t base, int exp) {
    uint8_t res = 1U;
    uint8_t b = base;
    int e = exp;
    while (e > 0) {
        if (e & 1) {
            res = f->mul[res][b];
        }
        b = f->mul[b][b];
        e >>= 1;
    }
    return res;
}

static int mat_rank(const Field *f, int rows, int cols, uint8_t *m) {
    int r = 0;
    for (int c = 0; c < cols && r < rows; ++c) {
        int piv = -1;
        for (int i = r; i < rows; ++i) {
            if (m[i * cols + c] != 0U) {
                piv = i;
                break;
            }
        }
        if (piv == -1) {
            continue;
        }
        if (piv != r) {
            for (int j = 0; j < cols; ++j) {
                uint8_t tmp = m[r * cols + j];
                m[r * cols + j] = m[piv * cols + j];
                m[piv * cols + j] = tmp;
            }
        }
        uint8_t inv = f->inv[m[r * cols + c]];
        for (int j = 0; j < cols; ++j) {
            m[r * cols + j] = f->mul[m[r * cols + j]][inv];
        }
        for (int i = 0; i < rows; ++i) {
            if (i != r && m[i * cols + c] != 0U) {
                uint8_t fac = m[i * cols + c];
                for (int j = 0; j < cols; ++j) {
                    m[i * cols + j] = f->sub[m[i * cols + j]][f->mul[fac][m[r * cols + j]]];
                }
            }
        }
        ++r;
    }
    return r;
}

static int mat_nullspace(const Field *f, int rows, int cols, const uint8_t *in, uint8_t *out_basis) {
    uint8_t *m = (uint8_t *)malloc((size_t)(rows * cols));
    int *pivs = (int *)malloc((size_t)cols * sizeof(int));
    bool *is_piv = (bool *)calloc((size_t)cols, sizeof(bool));
    if (!m || !pivs || !is_piv) {
        fprintf(stderr, "allocation failure\n");
        exit(2);
    }
    memcpy(m, in, (size_t)(rows * cols));
    int r = 0;
    for (int c = 0; c < cols && r < rows; ++c) {
        int piv = -1;
        for (int i = r; i < rows; ++i) {
            if (m[i * cols + c] != 0U) {
                piv = i;
                break;
            }
        }
        if (piv == -1) {
            continue;
        }
        if (piv != r) {
            for (int j = 0; j < cols; ++j) {
                uint8_t tmp = m[r * cols + j];
                m[r * cols + j] = m[piv * cols + j];
                m[piv * cols + j] = tmp;
            }
        }
        uint8_t inv = f->inv[m[r * cols + c]];
        for (int j = 0; j < cols; ++j) {
            m[r * cols + j] = f->mul[m[r * cols + j]][inv];
        }
        for (int i = 0; i < rows; ++i) {
            if (i != r && m[i * cols + c] != 0U) {
                uint8_t fac = m[i * cols + c];
                for (int j = 0; j < cols; ++j) {
                    m[i * cols + j] = f->sub[m[i * cols + j]][f->mul[fac][m[r * cols + j]]];
                }
            }
        }
        pivs[r] = c;
        is_piv[c] = true;
        ++r;
    }
    int nfree = 0;
    for (int fc = 0; fc < cols; ++fc) {
        if (is_piv[fc]) {
            continue;
        }
        uint8_t *vec = &out_basis[nfree * cols];
        memset(vec, 0, (size_t)cols);
        vec[fc] = 1U;
        for (int i = 0; i < r; ++i) {
            vec[pivs[i]] = f->sub[0][m[i * cols + fc]];
        }
        ++nfree;
    }
    free(m);
    free(pivs);
    free(is_piv);
    return nfree;
}

static int schur_rank(const Field *f, int ra, const uint8_t *a, int rb, const uint8_t *b, int cols) {
    uint8_t *prods = (uint8_t *)malloc((size_t)(ra * rb * cols));
    if (!prods) {
        exit(2);
    }
    int row = 0;
    for (int i = 0; i < ra; ++i) {
        for (int j = 0; j < rb; ++j) {
            for (int c = 0; c < cols; ++c) {
                prods[row * cols + c] = f->mul[a[i * cols + c]][b[j * cols + c]];
            }
            ++row;
        }
    }
    int rk = mat_rank(f, ra * rb, cols, prods);
    free(prods);
    return rk;
}

static void circulant(const Field *f, int L, int nterms, const int *shifts, const int *coeffs, uint8_t *out) {
    memset(out, 0, (size_t)(L * L));
    for (int t = 0; t < nterms; ++t) {
        uint8_t cf = (uint8_t)((coeffs[t] % f->q + f->q) % f->q);
        for (int i = 0; i < L; ++i) {
            int j = (i + shifts[t]) % L;
            out[i * L + j] = f->add[out[i * L + j]][cf];
        }
    }
}

static int dot4(int a, int b) {
    int x = a & b;
    return ((x & 1) + ((x >> 1) & 1) + ((x >> 2) & 1) + ((x >> 3) & 1)) & 1;
}

static int gf2_rank_u16(int n, const uint16_t *masks) {
    uint16_t basis[16];
    int nb = 0;
    for (int i = 0; i < n; ++i) {
        uint16_t x = masks[i];
        for (int b = 0; b < nb; ++b) {
            if ((uint16_t)(x ^ basis[b]) < x) {
                x = (uint16_t)(x ^ basis[b]);
            }
        }
        if (x != 0U) {
            basis[nb++] = x;
            for (int j = nb - 1; j > 0; --j) {
                if (basis[j] > basis[j - 1]) {
                    uint16_t t = basis[j];
                    basis[j] = basis[j - 1];
                    basis[j - 1] = t;
                }
            }
        }
    }
    return nb;
}

static uint8_t mv6(const uint8_t cols[6], uint8_t v) {
    uint8_t out = 0U;
    for (int j = 0; j < 6; ++j) {
        if ((v >> j) & 1U) {
            out ^= cols[j];
        }
    }
    return out;
}

static void mm6(const uint8_t c1[6], const uint8_t c2[6], uint8_t out[6]) {
    uint8_t tmp[6];
    for (int j = 0; j < 6; ++j) {
        tmp[j] = mv6(c1, c2[j]);
    }
    memcpy(out, tmp, 6);
}

static int mat_order6(const uint8_t c[6]) {
    const uint8_t id6[6] = {1, 2, 4, 8, 16, 32};
    uint8_t cur[6];
    memcpy(cur, c, 6);
    for (int k = 1; k <= 100; ++k) {
        if (memcmp(cur, id6, 6) == 0) {
            return k;
        }
        mm6(cur, c, cur);
    }
    return -1;
}

static uint8_t symp6(uint8_t x, uint8_t y) {
    uint8_t s = 0U;
    for (int i = 0; i < 3; ++i) {
        s ^= (uint8_t)(((x >> i) & 1U) & ((y >> (i + 3)) & 1U));
        s ^= (uint8_t)(((x >> (i + 3)) & 1U) & ((y >> i) & 1U));
    }
    return s;
}

static void verify_asm_vs_c(void) {
#ifdef USE_NASM_ASM
    for (uint8_t a = 0; a < 8; ++a) {
        if (gf8_sq_asm(a) != gf8_sq_c(a) || gf8_pow7_asm(a) != gf8_pow7_c(a)) {
            fprintf(stderr, "ASM vs C mismatch on unary GF(8) op for a=%u\n", a);
            exit(3);
        }
        for (uint8_t b = 0; b < 8; ++b) {
            if (gf8_mul_asm(a, b) != gf8_mul_c(a, b)) {
                fprintf(stderr, "ASM vs C mismatch on gf8_mul(%u,%u)\n", a, b);
                exit(3);
            }
        }
    }
    const uint16_t sample_tts[4] = {0x8888U, 0x8000U, 0xA55AU, 0x1234U};
    for (int t = 0; t < 4; ++t) {
        for (uint8_t s = 0; s < 16; ++s) {
            if (anf16_xor_deriv_asm(sample_tts[t], s) != anf16_xor_deriv_c(sample_tts[t], s)) {
                fprintf(stderr, "ASM vs C mismatch on anf16_xor_deriv\n");
                exit(3);
            }
        }
    }
#endif
}

int main(int argc, char **argv) {
    (void)argc;
    (void)argv;

    verify_asm_vs_c();

    Field gf5 = make_gfp(5);
    Field gf8 = make_gf8();
    Field gf9 = make_gf9();
    Field gf11 = make_gfp(11);

    /* ---------- Pillar I ---------- */
    uint8_t hz13[6 * 13];
    memset(hz13, 0, sizeof(hz13));
    const uint8_t h_rep3[2][3] = {{1, 4, 0}, {0, 1, 4}};
    for (int i = 0; i < 3; ++i) {
        for (int r = 0; r < 2; ++r) {
            for (int c = 0; c < 3; ++c) {
                hz13[(i * 2 + r) * 13 + (i * 3 + c)] = h_rep3[r][c];
            }
            for (int c = 0; c < 2; ++c) {
                hz13[(i * 2 + r) * 13 + (9 + c * 2 + r)] = gf5.sub[0][h_rep3[c][i]];
            }
        }
    }
    uint8_t d13[13 * 13];
    int dim_d13 = mat_nullspace(&gf5, 6, 13, hz13, d13);
    int hgp13_rank = schur_rank(&gf5, dim_d13, d13, dim_d13, d13, 13);

    uint8_t a0[9], a1[9], b0[9], b1[9];
    const int s01[2] = {0, 1}, s02[2] = {0, 2};
    const int c11[2] = {1, 1}, c12[2] = {1, 2};
    circulant(&gf5, 3, 2, s01, c11, a0);
    circulant(&gf5, 3, 2, s01, c12, a1);
    circulant(&gf5, 3, 2, s01, c11, b0);
    circulant(&gf5, 3, 2, s02, c11, b1);
    uint8_t hz15[6 * 15];
    memset(hz15, 0, sizeof(hz15));
    for (int i = 0; i < 3; ++i) {
        for (int j = 0; j < 3; ++j) {
            hz15[i * 15 + j] = b0[i * 3 + j];
            hz15[i * 15 + 3 + j] = b1[i * 3 + j];
            hz15[i * 15 + 12 + j] = gf5.sub[0][a0[j * 3 + i]];
            hz15[(i + 3) * 15 + 6 + j] = b0[i * 3 + j];
            hz15[(i + 3) * 15 + 9 + j] = b1[i * 3 + j];
            hz15[(i + 3) * 15 + 12 + j] = gf5.sub[0][a1[j * 3 + i]];
        }
    }
    uint8_t d15[15 * 15];
    int dim_d15 = mat_nullspace(&gf5, 6, 15, hz15, d15);
    int lp15_rank = schur_rank(&gf5, dim_d15, d15, dim_d15, d15, 15);

    uint8_t id2[4], p1[4], p2[4], z2[4];
    memset(z2, 0, sizeof(z2));
    const int s0_1[1] = {0}, c1_1[1] = {1};
    circulant(&gf5, 2, 1, s0_1, c1_1, id2);
    circulant(&gf5, 2, 2, s01, c11, p1);
    circulant(&gf5, 2, 2, s01, c12, p2);
    const uint8_t *blk[2][3] = {{id2, p1, z2}, {z2, id2, p2}};
    uint8_t hz26[12 * 26];
    memset(hz26, 0, sizeof(hz26));
    int r26 = 0;
    for (int ro = 0; ro < 3; ++ro) {
        for (int ri = 0; ri < 2; ++ri) {
            for (int sr = 0; sr < 2; ++sr) {
                int col = 0;
                for (int co = 0; co < 3; ++co) {
                    for (int ci = 0; ci < 3; ++ci) {
                        const uint8_t *b = (ro == co) ? blk[ri][ci] : z2;
                        hz26[r26 * 26 + col++] = b[sr * 2 + 0];
                        hz26[r26 * 26 + col++] = b[sr * 2 + 1];
                    }
                }
                for (int co = 0; co < 2; ++co) {
                    for (int ci = 0; ci < 2; ++ci) {
                        if (ri == ci) {
                            const uint8_t *t = blk[co][ro];
                            hz26[r26 * 26 + col++] = gf5.sub[0][t[0 * 2 + sr]];
                            hz26[r26 * 26 + col++] = gf5.sub[0][t[1 * 2 + sr]];
                        } else {
                            hz26[r26 * 26 + col++] = 0U;
                            hz26[r26 * 26 + col++] = 0U;
                        }
                    }
                }
                ++r26;
            }
        }
    }
    uint8_t d26[26 * 26];
    int dim_d26 = mat_nullspace(&gf5, 12, 26, hz26, d26);
    int lp26_rank = schur_rank(&gf5, dim_d26, d26, dim_d26, d26, 26);

    uint8_t bb_a[36], bb_b[36];
    const int s_bba[3] = {0, 1, 2}, c_bba[3] = {1, 1, 2};
    const int s_bbb[3] = {0, 1, 3}, c_bbb[3] = {1, 1, 3};
    circulant(&gf5, 6, 3, s_bba, c_bba, bb_a);
    circulant(&gf5, 6, 3, s_bbb, c_bbb, bb_b);
    uint8_t hz12[6 * 12];
    for (int i = 0; i < 6; ++i) {
        for (int j = 0; j < 6; ++j) {
            hz12[i * 12 + j] = bb_b[i * 6 + j];
            hz12[i * 12 + 6 + j] = gf5.sub[0][bb_a[j * 6 + i]];
        }
    }
    uint8_t d12[12 * 12];
    int dim_d12 = mat_nullspace(&gf5, 6, 12, hz12, d12);
    int bb12_rank = schur_rank(&gf5, dim_d12, d12, dim_d12, d12, 12);

    /* ---------- Pillar II ---------- */
    const uint8_t d4[2][4] = {{1, 1, 0, 0}, {0, 0, 1, 1}};
    uint8_t trip4[4 * 4];
    for (int u = 0; u < 2; ++u) {
        for (int v = 0; v < 2; ++v) {
            for (int i = 0; i < 4; ++i) {
                trip4[(u * 2 + v) * 4 + i] = gf5.mul[d4[u][i]][d4[v][i]];
            }
        }
    }
    uint8_t a3_4[4 * 4];
    int kappa3_4 = mat_nullspace(&gf5, 4, 4, trip4, a3_4);
    uint8_t ev4[4];
    for (int r = 0; r < kappa3_4; ++r) {
        uint8_t acc = 0U;
        for (int i = 0; i < 4; ++i) {
            acc = gf5.add[acc][gf5.mul[a3_4[r * 4 + i]][fpow(&gf5, d4[0][i], 3)]];
        }
        ev4[r] = acc;
    }
    int dim_q3_4 = mat_rank(&gf5, kappa3_4, 1, ev4);

    uint8_t cx10[2][10], d10[3][10];
    for (int deg = 0; deg < 3; ++deg) {
        for (int i = 0; i < 10; ++i) {
            d10[deg][i] = fpow(&gf11, (uint8_t)(i + 1), deg);
            if (deg < 2) {
                cx10[deg][i] = d10[deg][i];
            }
        }
    }
    uint8_t trip10[18 * 10];
    int tr = 0;
    for (int c = 0; c < 2; ++c) {
        for (int u = 0; u < 3; ++u) {
            for (int v = 0; v < 3; ++v) {
                for (int i = 0; i < 10; ++i) {
                    trip10[tr * 10 + i] = gf11.mul[cx10[c][i]][gf11.mul[d10[u][i]][d10[v][i]]];
                }
                ++tr;
            }
        }
    }
    uint8_t a3_10[10 * 10];
    int kappa3_10 = mat_nullspace(&gf11, 18, 10, trip10, a3_10);
    uint8_t ev10[10];
    for (int r = 0; r < kappa3_10; ++r) {
        uint8_t acc = 0U;
        for (int i = 0; i < 10; ++i) {
            acc = gf11.add[acc][gf11.mul[a3_10[r * 10 + i]][fpow(&gf11, d10[2][i], 3)]];
        }
        ev10[r] = acc;
    }
    int dim_q3_10 = mat_rank(&gf11, kappa3_10, 1, ev10);

    /* ---------- Pillar III ---------- */
    const uint8_t f8_d[5 * 12] = {
        1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
        3, 1, 1, 2, 0, 3, 1, 1, 4, 0, 4, 2,
        6, 7, 1, 2, 4, 3, 6, 1, 5, 0, 6, 1,
        3, 6, 4, 0, 4, 4, 1, 3, 4, 0, 1, 6,
        2, 4, 6, 3, 7, 0, 4, 4, 0, 5, 0, 1
    };
    uint8_t f8_d_frob[5 * 12];
    for (int i = 0; i < 60; ++i) {
        f8_d_frob[i] = gf8.frob[f8_d[i]];
    }
    int f8_class_rank = schur_rank(&gf8, 5, f8_d, 5, f8_d, 12);
    int f8_frob_rank = schur_rank(&gf8, 5, f8_d, 5, f8_d_frob, 12);

    uint8_t pow7[8];
    for (uint8_t x = 0; x < 8; ++x) {
        pow7[x] = gf8_pow7(x);
    }
    uint8_t scaled8[5][8][12];
    for (int r = 0; r < 5; ++r) {
        for (int s = 0; s < 8; ++s) {
            for (int i = 0; i < 12; ++i) {
                scaled8[r][s][i] = gf8.mul[s][f8_d[r * 12 + i]];
            }
        }
    }
    int checked = 0;
    int violations = 0;
    for (int c0 = 0; c0 < 8; ++c0) {
        for (int c1 = 0; c1 < 8; ++c1) {
            for (int c2 = 0; c2 < 8; ++c2) {
                for (int c3 = 0; c3 < 8; ++c3) {
                    for (int c4 = 0; c4 < 8; ++c4) {
                        uint8_t cw[12];
                        uint8_t fr = 0U;
                        for (int i = 0; i < 12; ++i) {
                            cw[i] = (uint8_t)(scaled8[0][c0][i] ^ scaled8[1][c1][i] ^
                                              scaled8[2][c2][i] ^ scaled8[3][c3][i] ^ scaled8[4][c4][i]);
                            fr ^= pow7[cw[i]];
                        }
                        for (uint8_t lam = 0; lam < 8; ++lam) {
                            uint8_t frc = 0U;
                            for (int i = 0; i < 12; ++i) {
                                frc ^= pow7[cw[i] ^ lam];
                            }
                            if (frc != fr) {
                                ++violations;
                            }
                            ++checked;
                        }
                    }
                }
            }
        }
    }
    uint8_t d3_8 = 0U;
    for (int mask = 0; mask < 8; ++mask) {
        for (int i = 0; i < 12; ++i) {
            uint8_t x = 0U;
            if (mask & 1) {
                x ^= f8_d[1 * 12 + i];
            }
            if (mask & 2) {
                x ^= gf8.mul[2][f8_d[1 * 12 + i]];
            }
            if (mask & 4) {
                x ^= f8_d[2 * 12 + i];
            }
            d3_8 ^= pow7[x];
        }
    }

    uint8_t f8_cyc7[3 * 7], f8_cyc7_f[3 * 7];
    for (int k = 0; k < 3; ++k) {
        for (int j = 0; j < 7; ++j) {
            f8_cyc7[k * 7 + j] = fpow(&gf8, 2U, (k * j) % 7);
            f8_cyc7_f[k * 7 + j] = gf8.frob[f8_cyc7[k * 7 + j]];
        }
    }
    int f8_cyc7_class = schur_rank(&gf8, 3, f8_cyc7, 3, f8_cyc7, 7);
    int f8_cyc7_frob = schur_rank(&gf8, 3, f8_cyc7, 3, f8_cyc7_f, 7);

    const uint8_t f9_d6[3 * 6] = {
        1, 0, 0, 1, 4, 7,
        0, 1, 0, 7, 8, 1,
        0, 0, 1, 5, 6, 7
    };
    uint8_t f9_d6_f[3 * 6];
    for (int i = 0; i < 18; ++i) {
        f9_d6_f[i] = gf9.frob[f9_d6[i]];
    }
    int f9_d6_class = schur_rank(&gf9, 3, f9_d6, 3, f9_d6, 6);
    int f9_d6_frob = schur_rank(&gf9, 3, f9_d6, 3, f9_d6_f, 6);

    uint8_t f9_cyc8[3 * 8], f9_cyc8_f[3 * 8];
    for (int k = 0; k < 3; ++k) {
        for (int j = 0; j < 8; ++j) {
            f9_cyc8[k * 8 + j] = fpow(&gf9, 4U, (k * j) % 8);
            f9_cyc8_f[k * 8 + j] = gf9.frob[f9_cyc8[k * 8 + j]];
        }
    }
    int f9_cyc8_class = schur_rank(&gf9, 3, f9_cyc8, 3, f9_cyc8, 8);
    int f9_cyc8_frob = schur_rank(&gf9, 3, f9_cyc8, 3, f9_cyc8_f, 8);

    /* ---------- Pillar IV ---------- */
    const int a_set[4] = {1, 4, 16, 21};
    const int neg_a[4] = {3, 12, 48, 63};
    uint8_t chars[64][64];
    const uint8_t pow2_mod5[4] = {1, 2, 4, 3};
    for (int gam = 0; gam < 64; ++gam) {
        int g0 = gam & 3, g1 = (gam >> 2) & 3, g2 = (gam >> 4) & 3;
        for (int x = 0; x < 64; ++x) {
            int e = (g0 * (x & 3) + g1 * ((x >> 2) & 3) + g2 * ((x >> 4) & 3)) & 3;
            chars[gam][x] = pow2_mod5[e];
        }
    }
    int log_modes = 0;
    int escaping = 0;
    for (int gam = 0; gam < 64; ++gam) {
        bool excl = false;
        for (int k = 0; k < 4; ++k) {
            if (gam == a_set[k] || gam == neg_a[k]) {
                excl = true;
            }
        }
        if (excl) {
            continue;
        }
        ++log_modes;
        int ng = ((4 - (gam & 3)) & 3) | (((4 - ((gam >> 2) & 3)) & 3) << 2) |
                 (((4 - ((gam >> 4) & 3)) & 3) << 4);
        bool orth_cx = true;
        for (int k = 0; k < 4; ++k) {
            int acc = 0;
            for (int i = 0; i < 64; ++i) {
                acc += chars[ng][i] * chars[a_set[k]][i];
            }
            if (acc % 5 != 0) {
                orth_cx = false;
            }
        }
        bool sel_ok = true;
        for (int d = 0; d < 64; ++d) {
            int acc = 0;
            for (int i = 0; i < 64; ++i) {
                acc += chars[ng][i] * chars[d][i];
            }
            if (d == gam ? (acc % 5 != 4) : (acc % 5 != 0)) {
                sel_ok = false;
            }
        }
        int dot00 = 0, dot0g = 0, dotng0 = 0, dotngg = 0;
        for (int i = 0; i < 64; ++i) {
            dot00 += chars[0][i] * chars[0][i];
            dot0g += chars[0][i] * chars[gam][i];
            dotng0 += chars[ng][i] * chars[0][i];
            dotngg += chars[ng][i] * chars[gam][i];
        }
        int d3 = (2 * ((dot00 % 5) * (dotngg % 5) + 2 * (dot0g % 5) * (dotng0 % 5))) % 5;
        if (orth_cx && sel_ok && d3 != 0) {
            ++escaping;
        }
    }
    int q0 = 0;
    for (int i = 0; i < 64; ++i) {
        q0 += chars[0][i] * chars[0][i];
    }
    int level4_diff4 = (24 * (q0 % 5) * (q0 % 5)) % 5;

    uint8_t *prod1 = (uint8_t *)malloc(4 * 60 * 64);
    if (!prod1) {
        exit(2);
    }
    int p1r = 0;
    for (int k = 0; k < 4; ++k) {
        for (int g = 0; g < 64; ++g) {
            bool is_na = (g == 3 || g == 12 || g == 48 || g == 63);
            if (is_na) {
                continue;
            }
            for (int i = 0; i < 64; ++i) {
                prod1[p1r * 64 + i] = (uint8_t)((chars[a_set[k]][i] * chars[g][i]) % 5);
            }
            ++p1r;
        }
    }
    int q1_dim = 64 - mat_rank(&gf5, p1r, 64, prod1);
    free(prod1);

    const uint8_t hgp13_b[7][13] = {
        {1, 0, 0, 4, 0, 0, 0, 0, 0, 1, 0, 0, 0},
        {0, 1, 0, 0, 4, 0, 0, 0, 0, 4, 1, 0, 0},
        {0, 0, 1, 0, 0, 4, 0, 0, 0, 0, 4, 0, 0},
        {0, 0, 0, 1, 0, 0, 4, 0, 0, 0, 0, 1, 0},
        {0, 0, 0, 0, 1, 0, 0, 4, 0, 0, 0, 4, 1},
        {0, 0, 0, 0, 0, 1, 0, 0, 4, 0, 0, 0, 4},
        {1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    };
    const int n_cx_triples = 6 * 28;
    uint8_t *tau_cx = (uint8_t *)malloc((size_t)((n_cx_triples + 1) * 169));
    uint8_t *tau_cx_copy = (uint8_t *)malloc((size_t)(n_cx_triples * 169));
    if (!tau_cx || !tau_cx_copy) {
        exit(2);
    }
    int trow = 0;
    for (int p = 0; p < 6; ++p) {
        for (int q = 0; q < 7; ++q) {
            for (int r = q; r < 7; ++r) {
                int col = 0;
                for (int i = 0; i < 13; ++i) {
                    tau_cx[trow * 169 + col++] =
                        (uint8_t)((hgp13_b[p][i] * hgp13_b[q][i] * hgp13_b[r][i]) % 5);
                }
                for (int i = 0; i < 13; ++i) {
                    for (int j = 0; j < 13; ++j) {
                        if (i != j) {
                            int v = 2 * (hgp13_b[p][i] * hgp13_b[q][i] * hgp13_b[r][j] +
                                         hgp13_b[p][i] * hgp13_b[r][i] * hgp13_b[q][j] +
                                         hgp13_b[q][i] * hgp13_b[r][i] * hgp13_b[p][j]);
                            tau_cx[trow * 169 + col++] = (uint8_t)(v % 5);
                        }
                    }
                }
                ++trow;
            }
        }
    }
    memcpy(tau_cx_copy, tau_cx, (size_t)(n_cx_triples * 169));
    int col = 0;
    for (int i = 0; i < 13; ++i) {
        tau_cx[trow * 169 + col++] = (uint8_t)((hgp13_b[6][i] * hgp13_b[6][i] * hgp13_b[6][i]) % 5);
    }
    for (int i = 0; i < 13; ++i) {
        for (int j = 0; j < 13; ++j) {
            if (i != j) {
                int v = 6 * hgp13_b[6][i] * hgp13_b[6][i] * hgp13_b[6][j];
                tau_cx[trow * 169 + col++] = (uint8_t)(v % 5);
            }
        }
    }
    int rk_cx = mat_rank(&gf5, n_cx_triples, 169, tau_cx_copy);
    int rk_all = mat_rank(&gf5, n_cx_triples + 1, 169, tau_cx);
    int hgp13_qdim = rk_all - rk_cx;
    free(tau_cx);
    free(tau_cx_copy);

    /* ---------- Pillar V ---------- */
    const int monos[11] = {3, 5, 6, 9, 10, 12, 7, 11, 13, 14, 15};
    uint16_t tt_masks[11];
    for (int k = 0; k < 11; ++k) {
        uint16_t m = 0U;
        for (int x = 0; x < 16; ++x) {
            if ((x & monos[k]) == monos[k]) {
                m |= (uint16_t)(1U << x);
            }
        }
        tt_masks[k] = m;
    }
    const int agl_rows[5][4] = {
        {2, 1, 4, 8},
        {2, 4, 8, 1},
        {3, 2, 4, 8},
        {1, 2, 4, 8},
        {8, 1, 2, 4}
    };
    const int agl_b[5] = {0, 0, 0, 1, 0};
    int gen_q_cols[5][11];
    int gen_p_tbl[5][16];
    for (int gi = 0; gi < 5; ++gi) {
        for (int p = 0; p < 16; ++p) {
            int out = 0;
            for (int j = 0; j < 4; ++j) {
                int bit = 0;
                for (int i = 0; i < 4; ++i) {
                    if (((agl_rows[gi][i] >> j) & 1) && ((p >> i) & 1)) {
                        bit ^= 1;
                    }
                }
                out |= (bit << j);
            }
            gen_p_tbl[gi][p] = out;
        }
        for (int k = 0; k < 11; ++k) {
            uint16_t tt_out = 0U;
            for (int x = 0; x < 16; ++x) {
                int y = (dot4(agl_rows[gi][0], x) | (dot4(agl_rows[gi][1], x) << 1) |
                         (dot4(agl_rows[gi][2], x) << 2) | (dot4(agl_rows[gi][3], x) << 3)) ^
                        agl_b[gi];
                if ((tt_masks[k] >> y) & 1U) {
                    tt_out |= (uint16_t)(1U << x);
                }
            }
            uint16_t anf = tt_out;
            anf ^= (uint16_t)((anf & 0x5555U) << 1);
            anf ^= (uint16_t)((anf & 0x3333U) << 2);
            anf ^= (uint16_t)((anf & 0x0F0FU) << 4);
            anf ^= (uint16_t)((anf & 0x00FFU) << 8);
            int q_out = 0;
            for (int j = 0; j < 11; ++j) {
                if ((anf >> monos[j]) & 1U) {
                    q_out |= (1 << j);
                }
            }
            gen_q_cols[gi][k] = q_out;
        }
    }

    int q_vis[2048];
    for (int i = 0; i < 2048; ++i) {
        q_vis[i] = -1;
    }
    int q_queue[2048];
    int q_orbits = 0;
    for (int q0 = 0; q0 < 2048; ++q0) {
        if (q_vis[q0] != -1) {
            continue;
        }
        int head = 0, tail = 0;
        q_vis[q0] = q_orbits;
        q_queue[tail++] = q0;
        while (head < tail) {
            int cur = q_queue[head++];
            for (int gi = 0; gi < 5; ++gi) {
                int nxt = 0;
                for (int k = 0; k < 11; ++k) {
                    if ((cur >> k) & 1) {
                        nxt ^= gen_q_cols[gi][k];
                    }
                }
                if (q_vis[nxt] == -1) {
                    q_vis[nxt] = q_orbits;
                    q_queue[tail++] = nxt;
                }
            }
        }
        ++q_orbits;
    }

    int *pq_vis = (int *)malloc(32768 * sizeof(int));
    int *pq_queue = (int *)malloc(32768 * sizeof(int));
    if (!pq_vis || !pq_queue) {
        exit(2);
    }
    for (int i = 0; i < 32768; ++i) {
        pq_vis[i] = -1;
    }
    int orbit_count = 0;
    int orbit_sum = 0;
    int rep_p[64], rep_q[64];
    for (int idx = 0; idx < 32768; ++idx) {
        if (pq_vis[idx] != -1) {
            continue;
        }
        rep_p[orbit_count] = idx >> 11;
        rep_q[orbit_count] = idx & 2047;
        int head = 0, tail = 0;
        pq_vis[idx] = orbit_count;
        pq_queue[tail++] = idx;
        while (head < tail) {
            int cur = pq_queue[head++];
            ++orbit_sum;
            int cp = cur >> 11, cq = cur & 2047;
            for (int gi = 0; gi < 5; ++gi) {
                int np = gen_p_tbl[gi][cp];
                int nq = 0;
                for (int k = 0; k < 11; ++k) {
                    if ((cq >> k) & 1) {
                        nq ^= gen_q_cols[gi][k];
                    }
                }
                int nidx = (np << 11) | nq;
                if (pq_vis[nidx] == -1) {
                    pq_vis[nidx] = orbit_count;
                    pq_queue[tail++] = nidx;
                }
            }
        }
        ++orbit_count;
    }
    free(pq_vis);
    free(pq_queue);

    int quartic_full14 = 0;
    for (int oid = 0; oid < orbit_count; ++oid) {
        if (rep_q[oid] < 1024) {
            continue;
        }
        uint16_t tt = 0U;
        for (int k = 0; k < 11; ++k) {
            if ((rep_q[oid] >> k) & 1) {
                tt ^= tt_masks[k];
            }
        }
        uint16_t derivs[15];
        for (int a = 1; a < 16; ++a) {
            uint16_t dtt = anf16_xor_deriv(tt, (uint8_t)a);
            int pa = dot4(rep_p[oid], a);
            uint16_t e0 = (uint16_t)(dtt & 1U);
            uint16_t mask = 0U;
            for (int x = 1; x < 16; ++x) {
                uint16_t ex = (uint16_t)(((dtt >> x) & 1U) ^ (uint16_t)(pa & dot4(rep_p[oid], x)));
                if ((ex ^ e0) != 0U) {
                    mask |= (uint16_t)(1U << (x - 1));
                }
            }
            derivs[a - 1] = mask;
        }
        if (gf2_rank_u16(15, derivs) == 14) {
            ++quartic_full14;
        }
    }

    const uint8_t e6_a[6] = {6, 3, 61, 36, 10, 63};
    const uint8_t e6_b[6] = {34, 22, 8, 4, 2, 1};
    uint8_t b2[6], e6_m[6];
    mm6(e6_b, e6_b, b2);
    mm6(e6_a, b2, e6_m);
    int ord_a = mat_order6(e6_a);
    int ord_b = mat_order6(e6_b);
    int ord_m = mat_order6(e6_m);

    uint64_t lags[256];
    int n_lags = 0;
    for (uint8_t v1 = 1; v1 < 64; ++v1) {
        for (uint8_t v2 = (uint8_t)(v1 + 1); v2 < 64; ++v2) {
            if (symp6(v1, v2) != 0U) {
                continue;
            }
            uint8_t v12 = (uint8_t)(v1 ^ v2);
            for (uint8_t v3 = (uint8_t)(v2 + 1); v3 < 64; ++v3) {
                if (v3 == v12 || symp6(v1, v3) != 0U || symp6(v2, v3) != 0U) {
                    continue;
                }
                uint8_t pts[8] = {
                    0, v1, v2, v12,
                    v3, (uint8_t)(v1 ^ v3), (uint8_t)(v2 ^ v3), (uint8_t)(v12 ^ v3)
                };
                uint64_t bm = 0ULL;
                for (int i = 0; i < 8; ++i) {
                    bm |= (1ULL << pts[i]);
                }
                bool dup = false;
                for (int j = 0; j < n_lags; ++j) {
                    if (lags[j] == bm) {
                        dup = true;
                        break;
                    }
                }
                if (!dup) {
                    lags[n_lags++] = bm;
                }
            }
        }
    }
    int inv_lags = 0;
    for (int idx = 0; idx < n_lags; ++idx) {
        uint64_t bm = lags[idx];
        bool ok = true;
        for (uint8_t x = 0; x < 64; ++x) {
            if (((bm >> x) & 1ULL) != 0ULL) {
                if (((bm >> mv6(e6_a, x)) & 1ULL) == 0ULL || ((bm >> mv6(e6_b, x)) & 1ULL) == 0ULL) {
                    ok = false;
                    break;
                }
            }
        }
        if (ok) {
            ++inv_lags;
        }
    }

    printf(
        "{\"pillar1_hgp\":{\"bb_1x1_n12_schur_rank\":%d,\"hgp_rep3_13_1_3_dim_d\":%d,"
        "\"hgp_rep3_13_1_3_saturated\":%s,\"hgp_rep3_13_1_3_schur_rank\":%d,"
        "\"lp_1x2_n15_schur_rank\":%d,\"lp_2x3_n26_schur_rank\":%d},"
        "\"pillar2_defect\":{\"rs_10_1_3_gf11_dim_q3\":%d,\"rs_10_1_3_gf11_kappa3\":%d,"
        "\"trivial_4_1_2_gf5_dim_q3\":%d,\"trivial_4_1_2_gf5_kappa3\":%d},"
        "\"pillar3_prime_power\":{\"gf8_12_4_2_classical_rank\":%d,"
        "\"gf8_12_4_2_css_transitions_checked\":%d,\"gf8_12_4_2_css_violations\":%d,"
        "\"gf8_12_4_2_diff3_nonzero\":%s,\"gf8_12_4_2_frob2_rank\":%d,"
        "\"gf8_cyc7_classical_rank\":%d,\"gf8_cyc7_frob2_rank\":%d,"
        "\"gf9_cyc8_classical_rank\":%d,\"gf9_cyc8_frob3_rank\":%d,"
        "\"gf9_d6_classical_rank\":%d,\"gf9_d6_frob3_rank\":%d},"
        "\"pillar4_two_local\":{\"hgp13_2local_cubic_quotient_dim\":%d,"
        "\"q3_star_1local_quad_dim\":%d,\"q3_star_level4_diff4_nonzero\":%s,"
        "\"q3_star_logical_modes\":%d,\"q3_star_modes_escaping_2local\":%d},"
        "\"pillar5_galois\":{\"agl42_orbit_count\":%d,\"agl42_orbit_size_sum\":%d,"
        "\"agl42_q_orbit_count\":%d,\"agl42_quartic_full_rank14_count\":%d,"
        "\"e6_a_order\":%d,\"e6_b_order\":%d,\"e6_invariant_lagrangians\":%d,"
        "\"e6_m_order\":%d,\"e6_total_lagrangians\":%d}}\n",
        bb12_rank, dim_d13, (hgp13_rank == 13) ? "true" : "false", hgp13_rank,
        lp15_rank, lp26_rank,
        dim_q3_10, kappa3_10, dim_q3_4, kappa3_4,
        f8_class_rank, checked, violations, (d3_8 != 0U) ? "true" : "false", f8_frob_rank,
        f8_cyc7_class, f8_cyc7_frob,
        f9_cyc8_class, f9_cyc8_frob, f9_d6_class, f9_d6_frob,
        hgp13_qdim, q1_dim, (level4_diff4 != 0) ? "true" : "false", log_modes, escaping,
        orbit_count, orbit_sum, q_orbits, quartic_full14,
        ord_a, ord_b, inv_lags, ord_m, n_lags
    );
    return 0;
}
