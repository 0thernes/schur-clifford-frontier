// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// Tsotchke Quantum Stack Bridge:
//   1. QGTL (tsotchke/quantum_geometric_tensor, pinned 770994aa) — Fubini-Study metric g_ij
//      and Berry curvature F_ij on the continuous 2-local escape manifold (numerical_approximation).
//   2. Quantum RNG (tsotchke/quantum_rng, pinned 36fd101c) — seeded deterministic randomized
//      stress verification of GF(8) Schur / Frobenius identities and E6 Sp(6,F2) symplectic invariance.

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifndef _WIN32
#include <sys/types.h>
#endif

#include "quantum_geometric/distributed/differential_geometry.h"
#include "quantum_rng/quantum_rng.h"

static uint8_t gf8_mul(uint8_t a, uint8_t b) {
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

static uint8_t gf8_pow7(uint8_t x) {
    return (x == 0) ? 0U : 1U;
}

static int symp6(int x, int y) {
    int s = 0;
    for (int i = 0; i < 3; ++i) {
        s ^= ((x >> i) & 1) & ((y >> (i + 3)) & 1);
        s ^= ((x >> (i + 3)) & 1) & ((y >> i) & 1);
    }
    return s;
}

static int mv6(const int cols[6], int v) {
    int out = 0;
    for (int j = 0; j < 6; ++j) {
        if ((v >> j) & 1) {
            out ^= cols[j];
        }
    }
    return out;
}

int main(void) {
    // ------------------------------------------------------------------------
    // Part 1: QGTL Fubini-Study metric & Berry curvature on 2-parameter
    // continuous 2-local phase-escape family |psi(theta, phi)> in C^8:
    //   |psi(theta, phi)> = [cos(theta/2) * e^{i * phi * E_k} |k> +
    //                        sin(theta/2) * e^{i * phi * F_k} |k+4>] / 2
    // for k in {0,1,2,3}, where E_k = k, F_k = k^2 (non-Clifford quadratic/cubic
    // escape spectrum mimicking Q3* 2-local diagonal phase evolution).
    // ------------------------------------------------------------------------
    const size_t dim = 8;
    const size_t nparams = 2;
    const double theta = 1.15;
    const double phi = 0.73;
    const double c = cos(theta * 0.5);
    const double s = sin(theta * 0.5);
    const double dc = -0.5 * s;
    const double ds = 0.5 * c;
    const double inv2 = 0.5;

    ComplexDouble psi[8];
    ComplexDouble dpsi[2 * 8];
    const double E[4] = {0.0, 1.0, 2.0, 3.0};
    const double F[4] = {0.0, 1.0, 4.0, 9.0};

    for (size_t k = 0; k < 4; ++k) {
        double p0 = phi * E[k];
        double p1 = phi * F[k];
        psi[k].real = inv2 * c * cos(p0);
        psi[k].imag = inv2 * c * sin(p0);
        psi[k + 4].real = inv2 * s * cos(p1);
        psi[k + 4].imag = inv2 * s * sin(p1);

        // d/dtheta
        dpsi[0 * dim + k].real = inv2 * dc * cos(p0);
        dpsi[0 * dim + k].imag = inv2 * dc * sin(p0);
        dpsi[0 * dim + k + 4].real = inv2 * ds * cos(p1);
        dpsi[0 * dim + k + 4].imag = inv2 * ds * sin(p1);

        // d/dphi = i * spectrum * psi
        dpsi[1 * dim + k].real = -E[k] * psi[k].imag;
        dpsi[1 * dim + k].imag = E[k] * psi[k].real;
        dpsi[1 * dim + k + 4].real = -F[k] * psi[k + 4].imag;
        dpsi[1 * dim + k + 4].imag = F[k] * psi[k + 4].real;
    }

    diffgeo_engine_t *eng = diffgeo_engine_create();
    if (!eng) {
        fprintf(stderr, "QGTL engine creation failed\n");
        return 1;
    }

    double g_metric[4] = {0, 0, 0, 0};
    double f_curv[4] = {0, 0, 0, 0};
    bool ok_g = diffgeo_compute_fubini_study(eng, psi, dim, dpsi, nparams, g_metric);
    bool ok_f = diffgeo_compute_berry_curvature(eng, psi, dim, dpsi, nparams, f_curv);
    diffgeo_engine_destroy(eng);
    if (!ok_g || !ok_f) {
        fprintf(stderr, "QGTL metric/curvature computation failed\n");
        return 2;
    }

    // Independent analytic cross-check:
    //   g_{00} = 1/4 = 0.25
    //   g_{11} = Var_psi(H) where H = diag(E_0..E_3, F_0..F_3)
    //   F_{01} = -2 Im <d_0 psi | d_1 psi> + 2 Im(<d_0 psi|psi><psi|d_1 psi>)
    double mean_h = 0.0, mean_h2 = 0.0;
    for (size_t k = 0; k < 4; ++k) {
        double p_lo = 0.25 * c * c;
        double p_hi = 0.25 * s * s;
        mean_h += p_lo * E[k] + p_hi * F[k];
        mean_h2 += p_lo * E[k] * E[k] + p_hi * F[k] * F[k];
    }
    double analytic_g00 = 0.25;
    double analytic_g11 = mean_h2 - mean_h * mean_h;
    double mean_E = 1.5, mean_F = 3.5;
    // <d_theta psi | d_phi psi> = i * (0.5 * c * (-0.5*s) * mean_E + 0.5 * s * (0.5*c) * mean_F)
    //Wait: d/dtheta(c) = -0.5 s, d/dtheta(s) = 0.5 c, and <d_0 psi|psi> = 0 (real amplitudes!).
    // So <d_0 psi|d_1 psi> = i * (c*dc * mean_E + s*ds * mean_F) = i * (0.5*c*s) * (mean_F - mean_E)
    // F_{01} = -2 Im(Q_{01}) = -c*s*(mean_F - mean_E) = -0.5 * sin(theta) * (3.5 - 1.5) = -sin(theta)
    double analytic_f01 = -sin(theta) * 0.5 * (mean_F - mean_E);
    double err_g00 = fabs(g_metric[0] - analytic_g00);
    double err_g11 = fabs(g_metric[3] - analytic_g11);
    double err_f01 = fabs(f_curv[1] - analytic_f01);

    // ------------------------------------------------------------------------
    // Part 2: Seeded Tsotchke Quantum RNG randomized algebraic stress tests
    // ------------------------------------------------------------------------
    const uint8_t seed[32] = "SCHUR-CLIFFORD-FRONTIER-2026-QR";
    qrng_ctx *qctx = NULL;
    if (qrng_init(&qctx, seed, sizeof(seed)) != QRNG_SUCCESS || !qctx) {
        fprintf(stderr, "QRNG init failed\n");
        return 3;
    }

    const uint8_t f8_12_d[5][12] = {
        {1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1},
        {3, 1, 1, 2, 0, 3, 1, 1, 4, 0, 4, 2},
        {6, 7, 1, 2, 4, 3, 6, 1, 5, 0, 6, 1},
        {3, 6, 4, 0, 4, 4, 1, 3, 4, 0, 1, 6},
        {2, 4, 6, 3, 7, 0, 4, 4, 0, 5, 0, 1},
    };
    const int e6_a[6] = {6, 3, 61, 36, 10, 63};
    const int e6_b[6] = {34, 22, 8, 4, 2, 1};

    int qrng_trials = 10000;
    int gf8_css_failures = 0;
    int e6_symp_failures = 0;
    uint8_t buf[8];
    for (int t = 0; t < qrng_trials; ++t) {
        if (qrng_bytes(qctx, buf, sizeof(buf)) != QRNG_SUCCESS) {
            qrng_free(qctx);
            return 4;
        }
        uint8_t cvec[5];
        for (int k = 0; k < 5; ++k) {
            cvec[k] = buf[k] & 7U;
        }
        uint8_t lam = buf[5] & 7U;
        uint8_t fr = 0, frc = 0;
        for (int i = 0; i < 12; ++i) {
            uint8_t x = 0;
            for (int k = 0; k < 5; ++k) {
                x ^= gf8_mul(cvec[k], f8_12_d[k][i]);
            }
            fr ^= gf8_pow7(x);
            frc ^= gf8_pow7(x ^ lam);
        }
        if (fr != frc) {
            ++gf8_css_failures;
        }

        int u = buf[6] & 63;
        int v = buf[7] & 63;
        if (symp6(mv6(e6_a, u), mv6(e6_a, v)) != symp6(u, v) ||
            symp6(mv6(e6_b, u), mv6(e6_b, v)) != symp6(u, v)) {
            ++e6_symp_failures;
        }
    }
    qrng_free(qctx);

    printf(
        "{\"epistemic_tier\":\"numerical_approximation\","
        "\"qgtl\":{\"theta\":%.6f,\"phi\":%.6f,"
        "\"g00\":%.12f,\"g01\":%.12f,\"g11\":%.12f,"
        "\"f01\":%.12f,\"f10\":%.12f,"
        "\"analytic_err_g00\":%.3e,\"analytic_err_g11\":%.3e,\"analytic_err_f01\":%.3e,"
        "\"analytic_match\":%s},"
        "\"qrng\":{\"seeded_deterministic\":true,\"trials\":%d,"
        "\"gf8_css_failures\":%d,\"e6_symp_failures\":%d}}\n",
        theta, phi,
        g_metric[0], g_metric[1], g_metric[3],
        f_curv[1], f_curv[2],
        err_g00, err_g11, err_f01,
        (err_g00 < 1e-12 && err_g11 < 1e-12 && err_f01 < 1e-12) ? "true" : "false",
        qrng_trials, gf8_css_failures, e6_symp_failures);

    return (err_g00 < 1e-12 && err_g11 < 1e-12 && err_f01 < 1e-12 &&
            gf8_css_failures == 0 && e6_symp_failures == 0)
               ? 0
               : 5;
}
