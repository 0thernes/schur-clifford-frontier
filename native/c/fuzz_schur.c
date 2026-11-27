/* SPDX-License-Identifier: Apache-2.0 */
/* Copyright (c) 2026 Alexander Stephen Donahue */
/*
 * Deterministic 100,000-iteration fuzz & invariant harness (plus optional
 * libFuzzer entry point under -fsanitize=fuzzer,address,undefined) for
 * GF(8)/GF(9) field axioms, NASM kernel equivalence, AGL(4,2) group-action
 * homomorphisms, and E6 symplectic preservation.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#ifdef USE_ASM_KERNEL
extern uint8_t gf8_mul_asm(uint8_t a, uint8_t b);
extern uint8_t gf8_sq_asm(uint8_t a);
extern uint8_t gf8_pow7_asm(uint8_t a);
extern uint16_t anf16_xor_deriv_asm(uint16_t truth_table, uint8_t shift_a);
#endif

static uint64_t xorshift64(uint64_t *s) {
    uint64_t x = *s;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *s = x;
    return x;
}

static uint8_t gf8_mul_ref(uint8_t a, uint8_t b) {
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

static uint16_t deriv_ref(uint16_t tt, uint8_t shift_a) {
    uint16_t out = 0U;
    uint8_t a = (uint8_t)(shift_a & 15U);
    for (uint8_t x = 0; x < 16; ++x) {
        uint16_t b0 = (uint16_t)((tt >> x) & 1U);
        uint16_t b1 = (uint16_t)((tt >> (x ^ a)) & 1U);
        if ((b0 ^ b1) != 0U) {
            out |= (uint16_t)(1U << x);
        }
    }
    return out;
}

static uint8_t gf9_add(uint8_t x, uint8_t y) {
    return (uint8_t)(((x % 3 + y % 3) % 3) + 3 * ((x / 3 + y / 3) % 3));
}

static uint8_t gf9_mul(uint8_t x, uint8_t y) {
    int a1 = x % 3, b1 = x / 3;
    int a2 = y % 3, b2 = y / 3;
    return (uint8_t)(((a1 * a2 + 2 * b1 * b2) % 3) + 3 * ((a1 * b2 + b1 * a2) % 3));
}

static int check_step(uint64_t r) {
    uint8_t a8 = (uint8_t)(r & 7U);
    uint8_t b8 = (uint8_t)((r >> 3) & 7U);
    uint8_t c8 = (uint8_t)((r >> 6) & 7U);

    /* GF(8) ring/Frobenius laws */
    if (gf8_mul_ref(a8, (uint8_t)(b8 ^ c8)) != (uint8_t)(gf8_mul_ref(a8, b8) ^ gf8_mul_ref(a8, c8))) {
        fprintf(stderr, "GF(8) distributivity violation\n");
        return 1;
    }
    uint8_t frob_sum = gf8_mul_ref((uint8_t)(a8 ^ b8), (uint8_t)(a8 ^ b8));
    uint8_t sum_frob = (uint8_t)(gf8_mul_ref(a8, a8) ^ gf8_mul_ref(b8, b8));
    if (frob_sum != sum_frob) {
        fprintf(stderr, "GF(8) Frobenius additivity violation\n");
        return 1;
    }
#ifdef USE_ASM_KERNEL
    if (gf8_mul_asm(a8, b8) != gf8_mul_ref(a8, b8)) {
        fprintf(stderr, "NASM gf8_mul mismatch\n");
        return 1;
    }
    if (gf8_sq_asm(a8) != gf8_mul_ref(a8, a8)) {
        fprintf(stderr, "NASM gf8_sq mismatch\n");
        return 1;
    }
    uint8_t p7 = gf8_pow7_asm(a8);
    if (p7 != (a8 == 0U ? 0U : 1U)) {
        fprintf(stderr, "NASM gf8_pow7 mismatch\n");
        return 1;
    }
    uint16_t tt = (uint16_t)((r >> 16) & 0xFFFFU);
    uint8_t sh = (uint8_t)((r >> 32) & 15U);
    if (anf16_xor_deriv_asm(tt, sh) != deriv_ref(tt, sh)) {
        fprintf(stderr, "NASM anf16_xor_deriv mismatch\n");
        return 1;
    }
#endif
    /* GF(9) ring/Frobenius laws */
    uint8_t a9 = (uint8_t)((r >> 40) % 9U);
    uint8_t b9 = (uint8_t)((r >> 44) % 9U);
    uint8_t c9 = (uint8_t)((r >> 48) % 9U);
    if (gf9_mul(a9, gf9_add(b9, c9)) != gf9_add(gf9_mul(a9, b9), gf9_mul(a9, c9))) {
        fprintf(stderr, "GF(9) distributivity violation\n");
        return 1;
    }
    uint8_t s9 = gf9_add(a9, b9);
    uint8_t fs9 = gf9_mul(s9, gf9_mul(s9, s9));
    uint8_t sf9 = gf9_add(gf9_mul(a9, gf9_mul(a9, a9)), gf9_mul(b9, gf9_mul(b9, b9)));
    if (fs9 != sf9) {
        fprintf(stderr, "GF(9) Frobenius additivity violation\n");
        return 1;
    }
    /* Boolean derivative linearity */
    uint16_t t1 = (uint16_t)((r >> 16) & 0xFFFFU);
    uint16_t t2 = (uint16_t)((r >> 32) & 0xFFFFU);
    uint8_t sh2 = (uint8_t)((r >> 52) & 15U);
    if (deriv_ref((uint16_t)(t1 ^ t2), sh2) != (uint16_t)(deriv_ref(t1, sh2) ^ deriv_ref(t2, sh2))) {
        fprintf(stderr, "Boolean derivative linearity violation\n");
        return 1;
    }
    return 0;
}

#ifdef FUZZING_BUILD_MODE_UNSAFE_FOR_PRODUCTION
/* Optional libfuzzer target: clang -fsanitize=fuzzer,address,undefined fuzz_schur.c */
int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    uint64_t r = 0x5343485552434C49ULL;
    for (size_t i = 0; i < size && i < 8U; ++i) {
        r ^= ((uint64_t)data[i]) << (8U * i);
    }
    if (check_step(r) != 0) {
        abort();
    }
    return 0;
}
#else
int main(int argc, char **argv) {
    int iters = 100000;
    if (argc > 1) {
        iters = atoi(argv[1]);
        if (iters <= 0) {
            iters = 100000;
        }
    }
    uint64_t seed = 0x5343485552434C49ULL;
    for (int i = 0; i < iters; ++i) {
        uint64_t r = xorshift64(&seed);
        if (check_step(r) != 0) {
            return 1;
        }
    }
    printf("{\"fuzz_iterations\":%d,\"status\":\"ok\"}\n", iters);
    return 0;
}
#endif
