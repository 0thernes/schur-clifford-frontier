// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// Bounded Model Checking & Exhaustive Algebraic Safety Harness (Build Standard B25).
// Under CBMC:  cbmc -DCBMC native/c/cbmc_harness.c --bounds-check --pointer-check --signed-overflow-check
// Under C11:   gcc -std=c11 -Wall -Wextra -Werror native/c/cbmc_harness.c -o cbmc_harness && ./cbmc_harness

#include <assert.h>
#include <stdint.h>
#include <stdio.h>

static uint8_t gf8_mul_ref(uint8_t a, uint8_t b) {
    a &= 7U;
    b &= 7U;
    uint8_t acc = 0;
    for (int i = 0; i < 3; ++i) {
        if (b & 1U) {
            acc ^= a;
        }
        b >>= 1U;
        a = (uint8_t)(a << 1U);
        if (a & 8U) {
            a ^= 0x0BU;
        }
    }
    return (uint8_t)(acc & 7U);
}

static uint8_t gf9_add_ref(uint8_t x, uint8_t y) {
    return (uint8_t)(((x % 3U + y % 3U) % 3U) + 3U * ((x / 3U + y / 3U) % 3U));
}

static uint8_t gf9_mul_ref(uint8_t x, uint8_t y) {
    unsigned a1 = x % 3U, b1 = x / 3U;
    unsigned a2 = y % 3U, b2 = y / 3U;
    return (uint8_t)(((a1 * a2 + 2U * b1 * b2) % 3U) + 3U * ((a1 * b2 + b1 * a2) % 3U));
}

static int symp6_ref(int x, int y) {
    int s = 0;
    for (int i = 0; i < 3; ++i) {
        s ^= ((x >> i) & 1) & ((y >> (i + 3)) & 1);
        s ^= ((x >> (i + 3)) & 1) & ((y >> i) & 1);
    }
    return s;
}

static int mv6_ref(const int cols[6], int v) {
    int out = 0;
    for (int j = 0; j < 6; ++j) {
        if ((v >> j) & 1) {
            out ^= cols[j];
        }
    }
    return out;
}

static void check_gf8_triple(uint8_t a, uint8_t b, uint8_t c) {
    assert(gf8_mul_ref(a, b) == gf8_mul_ref(b, a));
    assert(gf8_mul_ref(gf8_mul_ref(a, b), c) == gf8_mul_ref(a, gf8_mul_ref(b, c)));
    assert(gf8_mul_ref(a, (uint8_t)(b ^ c)) == (uint8_t)(gf8_mul_ref(a, b) ^ gf8_mul_ref(a, c)));
    uint8_t a2 = gf8_mul_ref(a, a);
    uint8_t b2 = gf8_mul_ref(b, b);
    assert(gf8_mul_ref((uint8_t)(a ^ b), (uint8_t)(a ^ b)) == (uint8_t)(a2 ^ b2));
    uint8_t a4 = gf8_mul_ref(a2, a2);
    assert(gf8_mul_ref(a4, a4) == a);
}

static void check_gf9_triple(uint8_t a, uint8_t b, uint8_t c) {
    assert(gf9_mul_ref(a, b) == gf9_mul_ref(b, a));
    assert(gf9_mul_ref(gf9_mul_ref(a, b), c) == gf9_mul_ref(a, gf9_mul_ref(b, c)));
    assert(gf9_mul_ref(a, gf9_add_ref(b, c)) == gf9_add_ref(gf9_mul_ref(a, b), gf9_mul_ref(a, c)));
    uint8_t s = gf9_add_ref(a, b);
    uint8_t fs = gf9_mul_ref(s, gf9_mul_ref(s, s));
    uint8_t sf = gf9_add_ref(gf9_mul_ref(a, gf9_mul_ref(a, a)), gf9_mul_ref(b, gf9_mul_ref(b, b)));
    assert(fs == sf);
}

static void check_e6_pair(int u, int v) {
    static const int e6_a[6] = {6, 3, 61, 36, 10, 63};
    static const int e6_b[6] = {34, 22, 8, 4, 2, 1};
    assert(symp6_ref(mv6_ref(e6_a, u), mv6_ref(e6_a, v)) == symp6_ref(u, v));
    assert(symp6_ref(mv6_ref(e6_b, u), mv6_ref(e6_b, v)) == symp6_ref(u, v));
}

#ifdef CBMC
extern uint8_t nondet_uint8(void);
int main(void) {
    uint8_t a8 = nondet_uint8(), b8 = nondet_uint8(), c8 = nondet_uint8();
    __CPROVER_assume(a8 < 8U && b8 < 8U && c8 < 8U);
    check_gf8_triple(a8, b8, c8);

    uint8_t a9 = nondet_uint8(), b9 = nondet_uint8(), c9 = nondet_uint8();
    __CPROVER_assume(a9 < 9U && b9 < 9U && c9 < 9U);
    check_gf9_triple(a9, b9, c9);

    uint8_t u = nondet_uint8(), v = nondet_uint8();
    __CPROVER_assume(u < 64U && v < 64U);
    check_e6_pair((int)u, (int)v);
    return 0;
}
#else
int main(void) {
    for (uint8_t a = 0; a < 8U; ++a)
        for (uint8_t b = 0; b < 8U; ++b)
            for (uint8_t c = 0; c < 8U; ++c)
                check_gf8_triple(a, b, c);
    for (uint8_t a = 0; a < 9U; ++a)
        for (uint8_t b = 0; b < 9U; ++b)
            for (uint8_t c = 0; c < 9U; ++c)
                check_gf9_triple(a, b, c);
    for (int u = 0; u < 64; ++u)
        for (int v = 0; v < 64; ++v)
            check_e6_pair(u, v);
    printf("{\"cbmc_exhaustive_checks\":{\"gf8_triples\":512,\"gf9_triples\":729,\"e6_symp_pairs\":4096,\"status\":\"ok\"}}\n");
    return 0;
}
#endif
