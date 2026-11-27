// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// Bounded Model Checking harness (CBMC compatible; Build Standard B25).
// Run with: cbmc native/c/cbmc_harness.c --bounds-check --pointer-check --signed-overflow-check

#include <assert.h>
#include <stdint.h>

#ifdef CBMC
extern uint8_t nondet_uint8(void);
#define ASSUME(x) __CPROVER_assume(x)
#define ASSERT(x) __CPROVER_assert((x), "GF8 algebraic invariant")
#else
static uint8_t nondet_uint8(void) { return 3U; }
#define ASSUME(x) ((void)(x))
#define ASSERT(x) assert(x)
#endif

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

int main(void) {
    uint8_t a = nondet_uint8();
    uint8_t b = nondet_uint8();
    uint8_t c = nondet_uint8();
    ASSUME(a < 8U && b < 8U && c < 8U);

    // Commutativity, associativity, distributivity, Frobenius freshness, and Fermat x^8 = x
    ASSERT(gf8_mul_ref(a, b) == gf8_mul_ref(b, a));
    ASSERT(gf8_mul_ref(gf8_mul_ref(a, b), c) == gf8_mul_ref(a, gf8_mul_ref(b, c)));
    ASSERT(gf8_mul_ref(a, (uint8_t)(b ^ c)) == (uint8_t)(gf8_mul_ref(a, b) ^ gf8_mul_ref(a, c)));
    uint8_t a2 = gf8_mul_ref(a, a);
    uint8_t b2 = gf8_mul_ref(b, b);
    uint8_t ab2 = gf8_mul_ref((uint8_t)(a ^ b), (uint8_t)(a ^ b));
    ASSERT(ab2 == (uint8_t)(a2 ^ b2));
    uint8_t a4 = gf8_mul_ref(a2, a2);
    uint8_t a8 = gf8_mul_ref(a4, a4);
    ASSERT(a8 == a);
    return 0;
}
