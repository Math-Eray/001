/*
 * a063880_k3_small_a.c
 *
 * Rigorous exact certification of ALL k = 3 even cores
 *     n = 2^a * q1^e1 * q2^e2 * q3^e3   (5 <= q1 < q2 < q3 primes, e1, e2, e3 >= 2)
 * satisfying
 *     r(q1, e1) * r(q2, e2) * r(q3, e3) = (N + 3) / N,   N = 2^(a+1) - 1,
 * across ALL exponent triples (e1, e2, e3) in Z_{>=2}^3 simultaneously.
 *
 * Uses zero floating-point arithmetic in any decision:
 * - Fast exact __uint128_t path with explicit overflow guards;
 * - Exact GMP (mpz_t) arbitrary-precision fallback for any large-exponent branch
 *   and for resolving every tail-pinned prime triple (q1, q2, q3);
 * - Deterministic 64-bit Miller-Rabin primality test (exact for all n < 2^64,
 *   plus GMP mpz_probab_prime_p / exact check if >= 2^64).
 *
 * Build:
 *   gcc -O3 -Wall -Wextra -Werror -fopenmp scripts/a063880_k3_small_a.c -o /tmp/k3_small_a -lgmp
 * Usage:
 *   /tmp/k3_small_a A_LO A_HI
 *   /tmp/k3_small_a --selftest
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <stdbool.h>
#include <string.h>
#include <assert.h>
#include <time.h>
#include <omp.h>
#include <gmp.h>

typedef unsigned __int128 u128;

/* ---------- Prime sieve ---------- */
static uint8_t *g_is_comp = NULL;
static uint32_t *g_primes = NULL;
static size_t g_nprimes = 0;
static uint32_t g_sieve_limit = 0;

static void init_sieve(uint32_t limit) {
    if (limit <= g_sieve_limit) return;
    free(g_is_comp);
    free(g_primes);
    g_sieve_limit = limit;
    g_is_comp = (uint8_t *)calloc((size_t)limit + 1, 1);
    assert(g_is_comp != NULL);
    g_is_comp[0] = g_is_comp[1] = 1;
    for (uint64_t i = 2; i * i <= limit; ++i) {
        if (!g_is_comp[i]) {
            for (uint64_t j = i * i; j <= limit; j += i) g_is_comp[j] = 1;
        }
    }
    size_t cnt = 0;
    for (uint32_t i = 2; i <= limit; ++i) if (!g_is_comp[i]) ++cnt;
    g_primes = (uint32_t *)malloc(cnt * sizeof(uint32_t));
    assert(g_primes != NULL);
    size_t idx = 0;
    for (uint32_t i = 2; i <= limit; ++i) if (!g_is_comp[i]) g_primes[idx++] = i;
    g_nprimes = cnt;
}

/* ---------- Deterministic 64-bit Miller-Rabin ---------- */
static inline uint64_t mul_mod64(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)(((u128)a * (u128)b) % m);
}

static uint64_t pow_mod64(uint64_t a, uint64_t d, uint64_t m) {
    uint64_t r = 1;
    a %= m;
    while (d) {
        if (d & 1) r = mul_mod64(r, a, m);
        a = mul_mod64(a, a, m);
        d >>= 1;
    }
    return r;
}

static bool is_prime_u64(uint64_t n) {
    if (n <= g_sieve_limit) return !g_is_comp[n];
    if (n < 2) return false;
    if ((n & 1) == 0) return n == 2;
    if (n % 3 == 0) return n == 3;
    if (n % 5 == 0) return n == 5;
    if (n % 7 == 0) return n == 7;
    if (n % 11 == 0) return n == 11;
    if (n % 13 == 0) return n == 13;
    uint64_t d = n - 1;
    int s = 0;
    while ((d & 1) == 0) { d >>= 1; ++s; }
    /* Deterministic bases valid for all n < 2^64 (Sorenson & Webster 2015) */
    static const uint64_t bases[12] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (int i = 0; i < 12; ++i) {
        uint64_t a = bases[i];
        if (a >= n) break;
        uint64_t x = pow_mod64(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool composite = true;
        for (int r = 1; r < s; ++r) {
            x = mul_mod64(x, x, n);
            if (x == n - 1) { composite = false; break; }
        }
        if (composite) return false;
    }
    return true;
}

/* ---------- Exact u128 overflow-safe helpers ---------- */
static inline bool u128_mul_ok(u128 a, u128 b, u128 *out) {
    if (a == 0 || b == 0) { *out = 0; return true; }
    if (a > ((u128)-1) / b) return false;
    *out = a * b;
    return true;
}

/* Compute exact reduced r(q, e) = num / den in u128; returns false on overflow */
static bool r_u128(uint64_t q, int e, u128 *num, u128 *den) {
    u128 qe = 1;
    for (int i = 0; i < e; ++i) {
        if (!u128_mul_ok(qe, q, &qe)) return false;
    }
    u128 qe1;
    if (!u128_mul_ok(qe, q, &qe1)) return false;
    u128 sig = (qe1 - 1) / (q - 1);
    u128 usig = qe + 1;
    if (e & 1) {
        sig /= (q + 1);
        usig /= (q + 1);
    }
    *num = sig;
    *den = usig;
    return true;
}

/* Compute exact reduced r(q, e) = num / den in GMP */
static void r_mpz(mpz_t num, mpz_t den, uint64_t q, int e) {
    mpz_t qe, qe1;
    mpz_init(qe);
    mpz_init(qe1);
    mpz_ui_pow_ui(qe, q, (unsigned long)e);
    mpz_mul_ui(qe1, qe, q);
    mpz_sub_ui(num, qe1, 1);
    mpz_divexact_ui(num, num, q - 1);
    mpz_add_ui(den, qe, 1);
    if (e & 1) {
        mpz_divexact_ui(num, num, q + 1);
        mpz_divexact_ui(den, den, q + 1);
    }
    mpz_clear(qe);
    mpz_clear(qe1);
}

/* ---------- Exact counters & solution recording ---------- */
typedef struct {
    uint64_t pairs_checked;
    uint64_t u128_nodes;
    uint64_t gmp_fallbacks;
    uint64_t triples_solved;
    uint64_t sols_found;
} Stats;

typedef struct {
    uint64_t Tn, Td; /* exact target T = Tn / Td (reduced) */
    bool allow_eq_hi; /* true only in synthetic selftest if needed */
} TargetCtx;

static void record_solution(const TargetCtx *ctx, uint64_t q1, int e1,
                            uint64_t q2, int e2, uint64_t q3, int e3, Stats *st) {
    /* Double-check exact equality in GMP before recording */
    mpz_t n1, d1, n2, d2, n3, d3, lhs, rhs;
    mpz_inits(n1, d1, n2, d2, n3, d3, lhs, rhs, NULL);
    r_mpz(n1, d1, q1, e1);
    r_mpz(n2, d2, q2, e2);
    r_mpz(n3, d3, q3, e3);
    mpz_mul(lhs, n1, n2);
    mpz_mul(lhs, lhs, n3);
    mpz_mul_ui(lhs, lhs, ctx->Td);
    mpz_mul(rhs, d1, d2);
    mpz_mul(rhs, rhs, d3);
    mpz_mul_ui(rhs, rhs, ctx->Tn);
    assert(mpz_cmp(lhs, rhs) == 0);
    mpz_clears(n1, d1, n2, d2, n3, d3, lhs, rhs, NULL);

    #pragma omp critical
    {
        st->sols_found++;
        printf("  [SOLUTION FOUND] T=%llu/%llu: %llu^%d * %llu^%d * %llu^%d\n",
               (unsigned long long)ctx->Tn, (unsigned long long)ctx->Td,
               (unsigned long long)q1, e1,
               (unsigned long long)q2, e2,
               (unsigned long long)q3, e3);
        fflush(stdout);
    }
}

/*
 * Given exact U / V > 1 (mpz_t) and fixed prime q3 > 0, check in O(1) if there
 * exists an integer e3 >= e3_min such that r(q3, e3) == U / V.
 * Exact identity: (q3*V - (q3-1)*U) * q3^e3 = (q3-1)*U + V.
 * Returns e3 if found, else 0.
 */
static int exact_exp_for_prime_mpz(const mpz_t U, const mpz_t V, uint64_t q3, int e3_min) {
    mpz_t D3, M3, tmp, qpow;
    mpz_inits(D3, M3, tmp, qpow, NULL);
    mpz_mul_ui(D3, V, q3);
    mpz_mul_ui(tmp, U, q3 - 1);
    mpz_sub(D3, D3, tmp);
    if (mpz_sgn(D3) <= 0) {
        mpz_clears(D3, M3, tmp, qpow, NULL);
        return 0;
    }
    mpz_add(M3, tmp, V);
    int ans = 0;
    if (mpz_divisible_p(M3, D3)) {
        mpz_divexact(qpow, M3, D3);
        /* Check if qpow == q3^e3 for some e3 >= e3_min */
        int e = 0;
        while (mpz_cmp_ui(qpow, 1) > 0) {
            if (!mpz_divisible_ui_p(qpow, q3)) { e = -1; break; }
            mpz_divexact_ui(qpow, qpow, q3);
            ++e;
        }
        if (e >= e3_min) ans = e;
    }
    mpz_clears(D3, M3, tmp, qpow, NULL);
    return ans;
}

/* Fast u128 version of check_last_prime: given exact P = Pn/Pd < T = Tn/Td,
 * finds the unique odd integer q3 in [floor(V/Delta), floor(V/Delta)+1],
 * tests primality, and solves for e3 >= 2 in O(1).
 * Returns false ONLY if u128 overflows (caller falls back to GMP).
 */
static bool check_last_prime_u128(const TargetCtx *ctx, uint64_t q1, int e1,
                                  uint64_t q2, int e2, u128 Pn, u128 Pd, Stats *st) {
    u128 U, V;
    if (!u128_mul_ok(ctx->Tn, Pd, &U)) return false;
    if (!u128_mul_ok(ctx->Td, Pn, &V)) return false;
    assert(U > V);
    u128 delta = U - V;
    u128 m = V / delta;
    /* Candidate integers are m and m+1; pick the unique odd one */
    u128 q3_128 = (m & 1) ? m : (m + 1);
    if (q3_128 <= q2) return true;
    if (q3_128 > (u128)UINT64_MAX) return false;
    uint64_t q3 = (uint64_t)q3_128;
    if (!is_prime_u64(q3)) return true;

    /* Solve D3 * q3^e3 = M3 */
    u128 qV, qm1U;
    if (!u128_mul_ok(V, q3, &qV)) return false;
    if (!u128_mul_ok(U, q3 - 1, &qm1U)) return false;
    if (qV <= qm1U) return true;
    u128 D3 = qV - qm1U;
    if (qm1U > ((u128)-1) - V) return false;
    u128 M3 = qm1U + V;
    if (M3 % D3 != 0) return true;
    u128 qpow = M3 / D3;
    int e3 = 0;
    while (qpow > 1) {
        if (qpow % q3 != 0) return true;
        qpow /= q3;
        ++e3;
    }
    if (e3 >= 2) {
        record_solution(ctx, q1, e1, q2, e2, q3, e3, st);
    }
    return true;
}

static void check_last_prime_mpz(const TargetCtx *ctx, uint64_t q1, int e1,
                                 uint64_t q2, int e2, const mpz_t Pn, const mpz_t Pd, Stats *st) {
    mpz_t U, V, delta, m, q3_z;
    mpz_inits(U, V, delta, m, q3_z, NULL);
    mpz_mul_ui(U, Pd, ctx->Tn);
    mpz_mul_ui(V, Pn, ctx->Td);
    assert(mpz_cmp(U, V) > 0);
    mpz_sub(delta, U, V);
    mpz_fdiv_q(m, V, delta);
    if (mpz_even_p(m)) mpz_add_ui(q3_z, m, 1);
    else mpz_set(q3_z, m);

    if (mpz_cmp_ui(q3_z, q2) > 0) {
        if (mpz_fits_ulong_p(q3_z)) {
            uint64_t q3 = mpz_get_ui(q3_z);
            if (is_prime_u64(q3)) {
                int e3 = exact_exp_for_prime_mpz(U, V, q3, 2);
                if (e3 >= 2) record_solution(ctx, q1, e1, q2, e2, q3, e3, st);
            }
        } else {
            /* Ultra-rare q3 >= 2^64: check with GMP probable prime + exact equation */
            if (mpz_probab_prime_p(q3_z, 25) > 0) {
                mpz_t D3, M3, tmp, qpow, qm1;
                mpz_inits(D3, M3, tmp, qpow, qm1, NULL);
                mpz_sub_ui(qm1, q3_z, 1);
                mpz_mul(D3, V, q3_z);
                mpz_mul(tmp, U, qm1);
                mpz_sub(D3, D3, tmp);
                if (mpz_sgn(D3) > 0) {
                    mpz_add(M3, tmp, V);
                    if (mpz_divisible_p(M3, D3)) {
                        mpz_divexact(qpow, M3, D3);
                        int e = 0;
                        while (mpz_cmp_ui(qpow, 1) > 0) {
                            if (!mpz_divisible_p(qpow, q3_z)) { e = -1; break; }
                            mpz_divexact(qpow, qpow, q3_z);
                            ++e;
                        }
                        if (e >= 2) {
                            #pragma omp critical
                            {
                                st->sols_found++;
                                gmp_printf("  [HUGE SOLUTION] T=%llu/%llu: %llu^%d * %llu^%d * %Zd^%d\n",
                                           (unsigned long long)ctx->Tn, (unsigned long long)ctx->Td,
                                           (unsigned long long)q1, e1, (unsigned long long)q2, e2, q3_z, e);
                            }
                        }
                    }
                }
                mpz_clears(D3, M3, tmp, qpow, qm1, NULL);
            }
        }
    }
    mpz_clears(U, V, delta, m, q3_z, NULL);
}

/* ---------- Exact GMP solver for a FIXED prime triple (q1, q2, q3) ---------- */
static void solve_triple_rec(const TargetCtx *ctx, const uint64_t q[3],
                             int e[3], bool fixed[3], Stats *st) {
    mpz_t lo_n, lo_d, hi_n, hi_d, rn, rd, lhs, rhs;
    mpz_inits(lo_n, lo_d, hi_n, hi_d, rn, rd, lhs, rhs, NULL);
    mpz_set_ui(lo_n, 1); mpz_set_ui(lo_d, 1);
    mpz_set_ui(hi_n, 1); mpz_set_ui(hi_d, 1);

    int nfree = 0, free_idx = -1;
    for (int i = 0; i < 3; ++i) {
        r_mpz(rn, rd, q[i], e[i]);
        mpz_mul(lo_n, lo_n, rn);
        mpz_mul(lo_d, lo_d, rd);
        if (fixed[i]) {
            mpz_mul(hi_n, hi_n, rn);
            mpz_mul(hi_d, hi_d, rd);
        } else {
            mpz_mul_ui(hi_n, hi_n, q[i]);
            mpz_mul_ui(hi_d, hi_d, q[i] - 1);
            ++nfree;
            free_idx = i;
        }
    }

    /* Compare lo with T = Tn / Td */
    mpz_mul_ui(lhs, lo_n, ctx->Td);
    mpz_mul_ui(rhs, lo_d, ctx->Tn);
    int cmp_lo = mpz_cmp(lhs, rhs);
    if (cmp_lo >= 0) {
        if (cmp_lo == 0 && nfree == 0) {
            record_solution(ctx, q[0], e[0], q[1], e[1], q[2], e[2], st);
        }
        mpz_clears(lo_n, lo_d, hi_n, hi_d, rn, rd, lhs, rhs, NULL);
        return;
    }

    if (nfree == 0) {
        mpz_clears(lo_n, lo_d, hi_n, hi_d, rn, rd, lhs, rhs, NULL);
        return;
    }

    /* Compare hi with T = Tn / Td: since nfree >= 1, product is strictly < hi */
    mpz_mul_ui(lhs, hi_n, ctx->Td);
    mpz_mul_ui(rhs, hi_d, ctx->Tn);
    if (mpz_cmp(lhs, rhs) <= 0) {
        mpz_clears(lo_n, lo_d, hi_n, hi_d, rn, rd, lhs, rhs, NULL);
        return;
    }

    /* If exactly 1 variable is free, solve directly in O(1)! */
    if (nfree == 1) {
        mpz_t Pn, Pd, U, V;
        mpz_inits(Pn, Pd, U, V, NULL);
        mpz_set_ui(Pn, 1); mpz_set_ui(Pd, 1);
        for (int i = 0; i < 3; ++i) {
            if (i == free_idx) continue;
            r_mpz(rn, rd, q[i], e[i]);
            mpz_mul(Pn, Pn, rn);
            mpz_mul(Pd, Pd, rd);
        }
        mpz_mul_ui(U, Pd, ctx->Tn);
        mpz_mul_ui(V, Pn, ctx->Td);
        int ef = exact_exp_for_prime_mpz(U, V, q[free_idx], e[free_idx]);
        if (ef >= e[free_idx]) {
            int es[3] = {e[0], e[1], e[2]};
            es[free_idx] = ef;
            record_solution(ctx, q[0], es[0], q[1], es[1], q[2], es[2], st);
        }
        mpz_clears(Pn, Pd, U, V, lo_n, lo_d, hi_n, hi_d, rn, rd, lhs, rhs, NULL);
        return;
    }

    mpz_clears(lo_n, lo_d, hi_n, hi_d, rn, rd, lhs, rhs, NULL);

    /* Split free variable with smallest q_i^e_i (compare via mpz_ui_pow_ui) */
    int pick = -1;
    mpz_t best_pow, cur_pow;
    mpz_inits(best_pow, cur_pow, NULL);
    for (int i = 0; i < 3; ++i) {
        if (fixed[i]) continue;
        mpz_ui_pow_ui(cur_pow, q[i], (unsigned long)e[i]);
        if (pick < 0 || mpz_cmp(cur_pow, best_pow) < 0) {
            pick = i;
            mpz_set(best_pow, cur_pow);
        }
    }
    mpz_clears(best_pow, cur_pow, NULL);

    int e_a[3] = {e[0], e[1], e[2]};
    bool f_a[3] = {fixed[0], fixed[1], fixed[2]};
    f_a[pick] = true;
    solve_triple_rec(ctx, q, e_a, f_a, st);

    int e_b[3] = {e[0], e[1], e[2]};
    bool f_b[3] = {fixed[0], fixed[1], fixed[2]};
    e_b[pick] += 1;
    solve_triple_rec(ctx, q, e_b, f_b, st);
}

static void solve_fixed_triple(const TargetCtx *ctx, uint64_t q1, int e1_min, bool f1,
                               uint64_t q2, int e2_min, bool f2, uint64_t q3, Stats *st) {
    st->triples_solved++;
    uint64_t q[3] = {q1, q2, q3};
    int e[3] = {e1_min, e2_min, 2};
    bool fixed[3] = {f1, f2, false};
    solve_triple_rec(ctx, q, e, fixed, st);
}

/* ---------- Exact GMP pair solver ---------- */
static void solve_pair_mpz(const TargetCtx *ctx, uint64_t q1, uint64_t q2,
                           int e1, bool f1, int e2, bool f2, Stats *st) {
    mpz_t r1n, r1d, r2n, r2d, lo_n, lo_d, hi_n, hi_d, lhs, rhs;
    mpz_inits(r1n, r1d, r2n, r2d, lo_n, lo_d, hi_n, hi_d, lhs, rhs, NULL);

    r_mpz(r1n, r1d, q1, e1);
    r_mpz(r2n, r2d, q2, e2);
    mpz_mul(lo_n, r1n, r2n);
    mpz_mul(lo_d, r1d, r2d);

    /* If lo >= T, prune */
    mpz_mul_ui(lhs, lo_n, ctx->Td);
    mpz_mul_ui(rhs, lo_d, ctx->Tn);
    if (mpz_cmp(lhs, rhs) >= 0) {
        mpz_clears(r1n, r1d, r2n, r2d, lo_n, lo_d, hi_n, hi_d, lhs, rhs, NULL);
        return;
    }

    if (f1 && f2) {
        check_last_prime_mpz(ctx, q1, e1, q2, e2, lo_n, lo_d, st);
        mpz_clears(r1n, r1d, r2n, r2d, lo_n, lo_d, hi_n, hi_d, lhs, rhs, NULL);
        return;
    }

    /* Compute hi */
    if (f1) { mpz_set(hi_n, r1n); mpz_set(hi_d, r1d); }
    else    { mpz_set_ui(hi_n, q1); mpz_set_ui(hi_d, q1 - 1); }

    if (f2) { mpz_mul(hi_n, hi_n, r2n); mpz_mul(hi_d, hi_d, r2d); }
    else    { mpz_mul_ui(hi_n, hi_n, q2); mpz_mul_ui(hi_d, hi_d, q2 - 1); }

    mpz_mul_ui(lhs, hi_n, ctx->Td); /* Td * hi_n */
    mpz_mul_ui(rhs, hi_d, ctx->Tn); /* Tn * hi_d */
    int cmp_hi = mpz_cmp(lhs, rhs);

    if (cmp_hi == 0) {
        /* Guaranteed impossible for T = (N+3)/N by parity (2 unfixed) & M10 (1 unfixed) */
        assert(ctx->allow_eq_hi && "Unexpected hi == T (violates parity/M10!)");
        mpz_clears(r1n, r1d, r2n, r2d, lo_n, lo_d, hi_n, hi_d, lhs, rhs, NULL);
        return;
    }

    if (cmp_hi < 0) {
        /* hi < T: compute exact [q3_min, q3_max] */
        mpz_t Alo, Blo, Ahi, Bhi, q3min_z, q3max_z, diff_z;
        mpz_inits(Alo, Blo, Ahi, Bhi, q3min_z, q3max_z, diff_z, NULL);
        mpz_sub(Alo, rhs, lhs);   /* Tn*hi_d - Td*hi_n > 0 */
        mpz_set(Blo, lhs);        /* Td*hi_n */
        mpz_sub_ui(q3max_z, Blo, 1);
        mpz_fdiv_q(q3max_z, q3max_z, Alo);
        mpz_add_ui(q3max_z, q3max_z, 1);

        if (mpz_cmp_ui(q3max_z, q2) <= 0) {
            mpz_clears(Alo, Blo, Ahi, Bhi, q3min_z, q3max_z, diff_z,
                       r1n, r1d, r2n, r2d, lo_n, lo_d, hi_n, hi_d, lhs, rhs, NULL);
            return;
        }

        mpz_mul_ui(Bhi, lo_n, ctx->Td);
        mpz_mul_ui(Ahi, lo_d, ctx->Tn);
        mpz_sub(Ahi, Ahi, Bhi);   /* Tn*lo_d - Td*lo_n > 0 */
        mpz_fdiv_q(q3min_z, Bhi, Ahi);

        mpz_sub(diff_z, q3max_z, q3min_z);
        if (mpz_cmp_ui(diff_z, 2) <= 0) {
            /* Tail pinned to at most 2 odd integers! */
            if (mpz_cmp_ui(q3min_z, q2 + 1) < 0) mpz_set_ui(q3min_z, q2 + 1);
            if (mpz_even_p(q3min_z)) mpz_add_ui(q3min_z, q3min_z, 1);
            while (mpz_cmp(q3min_z, q3max_z) <= 0) {
                assert(mpz_fits_ulong_p(q3min_z) && "q3 exceeded 64 bits");
                uint64_t q3 = mpz_get_ui(q3min_z);
                if (is_prime_u64(q3)) {
                    solve_fixed_triple(ctx, q1, e1, f1, q2, e2, f2, q3, st);
                }
                mpz_add_ui(q3min_z, q3min_z, 2);
            }
            mpz_clears(Alo, Blo, Ahi, Bhi, q3min_z, q3max_z, diff_z,
                       r1n, r1d, r2n, r2d, lo_n, lo_d, hi_n, hi_d, lhs, rhs, NULL);
            return;
        }
        mpz_clears(Alo, Blo, Ahi, Bhi, q3min_z, q3max_z, diff_z, NULL);
    }

    /* Choose unfixed variable to split */
    bool split_first;
    if (f1) split_first = false;
    else if (f2) split_first = true;
    else {
        mpz_t p1, p2;
        mpz_inits(p1, p2, NULL);
        mpz_ui_pow_ui(p1, q1, (unsigned long)e1);
        mpz_ui_pow_ui(p2, q2, (unsigned long)e2);
        split_first = (mpz_cmp(p1, p2) <= 0);
        mpz_clears(p1, p2, NULL);
    }

    mpz_clears(r1n, r1d, r2n, r2d, lo_n, lo_d, hi_n, hi_d, lhs, rhs, NULL);

    if (split_first) {
        solve_pair_mpz(ctx, q1, q2, e1, true, e2, f2, st);
        solve_pair_mpz(ctx, q1, q2, e1 + 1, false, e2, f2, st);
    } else {
        solve_pair_mpz(ctx, q1, q2, e1, f1, e2, true, st);
        solve_pair_mpz(ctx, q1, q2, e1, f1, e2 + 1, false, st);
    }
}

/* ---------- Fast exact u128 pair solver with automatic GMP fallback ---------- */
static void solve_pair_u128(const TargetCtx *ctx, uint64_t q1, uint64_t q2,
                            int e1, bool f1, int e2, bool f2, Stats *st) {
    st->u128_nodes++;
    u128 r1n, r1d, r2n, r2d, lo_n, lo_d, lhs, rhs;
    if (!r_u128(q1, e1, &r1n, &r1d) ||
        !r_u128(q2, e2, &r2n, &r2d) ||
        !u128_mul_ok(r1n, r2n, &lo_n) ||
        !u128_mul_ok(r1d, r2d, &lo_d) ||
        !u128_mul_ok(lo_n, ctx->Td, &lhs) ||
        !u128_mul_ok(lo_d, ctx->Tn, &rhs)) {
        st->gmp_fallbacks++;
        solve_pair_mpz(ctx, q1, q2, e1, f1, e2, f2, st);
        return;
    }

    if (lhs >= rhs) return; /* lo >= T */

    if (f1 && f2) {
        if (!check_last_prime_u128(ctx, q1, e1, q2, e2, lo_n, lo_d, st)) {
            st->gmp_fallbacks++;
            solve_pair_mpz(ctx, q1, q2, e1, f1, e2, f2, st);
        }
        return;
    }

    u128 hi_n = f1 ? r1n : (u128)q1;
    u128 hi_d = f1 ? r1d : (u128)(q1 - 1);
    u128 h2n  = f2 ? r2n : (u128)q2;
    u128 h2d  = f2 ? r2d : (u128)(q2 - 1);
    u128 hi_lhs, hi_rhs;
    if (!u128_mul_ok(hi_n, h2n, &hi_n) ||
        !u128_mul_ok(hi_d, h2d, &hi_d) ||
        !u128_mul_ok(hi_n, ctx->Td, &hi_lhs) ||
        !u128_mul_ok(hi_d, ctx->Tn, &hi_rhs)) {
        st->gmp_fallbacks++;
        solve_pair_mpz(ctx, q1, q2, e1, f1, e2, f2, st);
        return;
    }

    if (hi_lhs == hi_rhs) {
        assert(ctx->allow_eq_hi && "Unexpected hi == T (violates parity/M10!)");
        return;
    }

    if (hi_lhs < hi_rhs) {
        u128 Alo = hi_rhs - hi_lhs;
        u128 Blo = hi_lhs;
        u128 q3_max = (Blo - 1) / Alo + 1;
        if (q3_max <= q2) return;

        u128 Ahi = rhs - lhs;
        u128 Bhi = lhs;
        u128 q3_min = Bhi / Ahi;

        if (q3_max <= q3_min + 2) {
            if (q3_max > (u128)UINT64_MAX) {
                st->gmp_fallbacks++;
                solve_pair_mpz(ctx, q1, q2, e1, f1, e2, f2, st);
                return;
            }
            uint64_t lo3 = (q3_min < (u128)q2 + 1) ? (q2 + 1) : (uint64_t)q3_min;
            uint64_t hi3 = (uint64_t)q3_max;
            if ((lo3 & 1) == 0) lo3++;
            for (uint64_t q3 = lo3; q3 <= hi3; q3 += 2) {
                if (is_prime_u64(q3)) {
                    solve_fixed_triple(ctx, q1, e1, f1, q2, e2, f2, q3, st);
                }
            }
            return;
        }
    }

    /* Split unfixed variable with smaller q_i^e_i (compare r1d vs r2d is safe proxy,
     * since r(q,e) den ~ q^e or q^(e-1); compare exact q^e if fits) */
    bool split_first;
    if (f1) split_first = false;
    else if (f2) split_first = true;
    else {
        u128 p1 = 1, p2 = 1;
        bool ok = true;
        for (int i = 0; i < e1 && ok; ++i) ok = u128_mul_ok(p1, q1, &p1);
        for (int i = 0; i < e2 && ok; ++i) ok = u128_mul_ok(p2, q2, &p2);
        if (!ok) {
            st->gmp_fallbacks++;
            solve_pair_mpz(ctx, q1, q2, e1, f1, e2, f2, st);
            return;
        }
        split_first = (p1 <= p2);
    }

    if (split_first) {
        solve_pair_u128(ctx, q1, q2, e1, true, e2, f2, st);
        solve_pair_u128(ctx, q1, q2, e1 + 1, false, e2, f2, st);
    } else {
        solve_pair_u128(ctx, q1, q2, e1, f1, e2, true, st);
        solve_pair_u128(ctx, q1, q2, e1, f1, e2 + 1, false, st);
    }
}

static uint64_t gcd_u64(uint64_t a, uint64_t b) {
    while (b) { uint64_t t = a % b; a = b; b = t; }
    return a;
}

/* ---------- Certify a single target T = Tn / Td for all 5 <= q1 < q2 < q3 ---------- */
static Stats certify_target(uint64_t Tn, uint64_t Td, bool allow_eq_hi) {
    uint64_t g = gcd_u64(Tn, Td);
    Tn /= g; Td /= g;
    TargetCtx ctx = { Tn, Td, allow_eq_hi };

    /* Collect all admissible q1: r(q1, 2) < T and (q1/(q1-1))^3 > T */
    /* Upper bound on q1: (q1/(q1-1))^3 > Tn/Td */
    size_t q1_cap = 4096, nq1 = 0;
    uint64_t *q1_list = (uint64_t *)malloc(q1_cap * sizeof(uint64_t));
    assert(q1_list != NULL);

    uint32_t max_q2_needed = 1000;
    bool q1_stopped = false;
    for (size_t i = 0; i < g_nprimes; ++i) {
        uint64_t q1 = g_primes[i];
        if (q1 < 5) continue;
        /* Check (q1/(q1-1))^3 > Tn/Td */
        u128 lhs3 = (u128)Td * q1 * q1 * q1;
        u128 rhs3 = (u128)Tn * (q1 - 1) * (q1 - 1) * (q1 - 1);
        if (lhs3 <= rhs3) { q1_stopped = true; break; }
        /* Check r(q1, 2) < Tn/Td */
        u128 r2n = (u128)q1 * q1 + q1 + 1;
        u128 r2d = (u128)q1 * q1 + 1;
        if (r2n * Td >= r2d * Tn) continue;

        if (nq1 == q1_cap) {
            q1_cap *= 2;
            q1_list = (uint64_t *)realloc(q1_list, q1_cap * sizeof(uint64_t));
            assert(q1_list != NULL);
        }
        q1_list[nq1++] = q1;

        /* Estimate q2 upper bound for sieve sizing */
        u128 q2_bound = 0;
        if ((u128)Td * q1 >= (u128)Tn * (q1 - 1)) {
            /* Subcase 2a: e1 = 2 forced (verify r(q1,3) > T) */
            u128 U1 = (u128)Tn * r2d;
            u128 V1 = (u128)Td * r2n;
            u128 D1 = U1 - V1;
            q2_bound = (2 * V1) / D1 + 4;
        } else {
            u128 U1 = (u128)Tn * (q1 - 1);
            u128 V1 = (u128)Td * q1;
            u128 D1 = U1 - V1;
            q2_bound = (2 * V1) / D1 + 4;
        }
        assert(q2_bound <= UINT32_MAX);
        if ((uint32_t)q2_bound > max_q2_needed) max_q2_needed = (uint32_t)q2_bound;
    }
    assert(q1_stopped && "Initial sieve exhausted before q1 upper bound!");

    init_sieve(max_q2_needed + 100);

    Stats total = {0, 0, 0, 0, 0};

    #pragma omp parallel
    {
        Stats loc = {0, 0, 0, 0, 0};
        #pragma omp for schedule(dynamic, 1)
        for (size_t idx = 0; idx < nq1; ++idx) {
            uint64_t q1 = q1_list[idx];
            bool subcase_e1_eq_2 = ((u128)Td * q1 >= (u128)Tn * (q1 - 1));
            u128 T1_n, T1_d;
            if (subcase_e1_eq_2) {
                /* Verify r(q1, 3) >= T strictly */
                u128 r3n = (u128)q1 * q1 + 1;
                u128 r3d = (u128)q1 * q1 - q1 + 1;
                if (r3n * Td < r3d * Tn) {
                    /* Only possible in synthetic selftest, never for T=(N+3)/N */
                    assert(allow_eq_hi && "r(q1,3) < T in subcase 2a!");
                }
                T1_n = (u128)Tn * ((u128)q1 * q1 + 1);
                T1_d = (u128)Td * ((u128)q1 * q1 + q1 + 1);
            } else {
                T1_n = (u128)Tn * (q1 - 1);
                T1_d = (u128)Td * q1;
            }

            /* Find first prime index > q1 via binary search */
            size_t lo = 0, hi = g_nprimes;
            while (lo < hi) {
                size_t mid = (lo + hi) / 2;
                if (g_primes[mid] <= q1) lo = mid + 1;
                else hi = mid;
            }

            u128 r1_2n = (u128)q1 * q1 + q1 + 1;
            u128 r1_2d = (u128)q1 * q1 + 1;

            bool q2_stopped = false;
            for (size_t j = lo; j < g_nprimes; ++j) {
                uint64_t q2 = g_primes[j];
                /* Stop once (q2/(q2-1))^2 <= T1_n / T1_d */
                u128 q2sq = (u128)q2 * q2;
                u128 q2m1sq = (u128)(q2 - 1) * (q2 - 1);
                /* T1_d * q2^2 <= T1_n * (q2-1)^2 (use u128 if safe, else mpz) */
                u128 lhs2, rhs2;
                bool cmp_stop;
                if (u128_mul_ok(T1_d, q2sq, &lhs2) && u128_mul_ok(T1_n, q2m1sq, &rhs2)) {
                    cmp_stop = (lhs2 <= rhs2);
                } else {
                    mpz_t m1, m2, t1d_z, t1n_z;
                    mpz_inits(m1, m2, t1d_z, t1n_z, NULL);
                    mpz_import(t1d_z, 1, -1, sizeof(u128), 0, 0, &T1_d);
                    mpz_import(t1n_z, 1, -1, sizeof(u128), 0, 0, &T1_n);
                    mpz_ui_pow_ui(m1, q2, 2);
                    mpz_mul(m1, m1, t1d_z);
                    mpz_ui_pow_ui(m2, q2 - 1, 2);
                    mpz_mul(m2, m2, t1n_z);
                    cmp_stop = (mpz_cmp(m1, m2) <= 0);
                    mpz_clears(m1, m2, t1d_z, t1n_z, NULL);
                }
                if (cmp_stop) { q2_stopped = true; break; }

                /* Quick skip if r(q1,2) * r(q2,2) >= T */
                u128 r2_2n = (u128)q2 * q2 + q2 + 1;
                u128 r2_2d = (u128)q2 * q2 + 1;
                u128 p2n, p2d, l2, r2;
                if (u128_mul_ok(r1_2n, r2_2n, &p2n) &&
                    u128_mul_ok(r1_2d, r2_2d, &p2d) &&
                    u128_mul_ok(p2n, Td, &l2) &&
                    u128_mul_ok(p2d, Tn, &r2)) {
                    if (l2 >= r2) continue;
                }

                loc.pairs_checked++;
                solve_pair_u128(&ctx, q1, q2, 2, subcase_e1_eq_2, 2, false, &loc);
            }
            assert(q2_stopped && "Sieve limit exhausted before q2 upper bound!");
        }
        #pragma omp critical
        {
            total.pairs_checked  += loc.pairs_checked;
            total.u128_nodes     += loc.u128_nodes;
            total.gmp_fallbacks  += loc.gmp_fallbacks;
            total.triples_solved += loc.triples_solved;
            total.sols_found     += loc.sols_found;
        }
    }

    free(q1_list);
    return total;
}

static void run_selftest(void) {
    printf("=== Running planted-solution self-tests ===\n");
    init_sieve(200000);
    /* Test 1: planted solution 5^2 * 7^3 * 11^4 */
    /* r(5,2)=31/26, r(7,3)=50/43, r(11,4)=16105/14642 -> exact product */
    struct { uint64_t q1; int e1; uint64_t q2; int e2; uint64_t q3; int e3; } tests[3] = {
        {5, 2, 7, 3, 11, 4},
        {7, 2, 11, 5, 19, 3},
        {13, 3, 17, 2, 29, 6}
    };
    for (int t = 0; t < 3; ++t) {
        mpz_t n1, d1, n2, d2, n3, d3, num, den, g;
        mpz_inits(n1, d1, n2, d2, n3, d3, num, den, g, NULL);
        r_mpz(n1, d1, tests[t].q1, tests[t].e1);
        r_mpz(n2, d2, tests[t].q2, tests[t].e2);
        r_mpz(n3, d3, tests[t].q3, tests[t].e3);
        mpz_mul(num, n1, n2); mpz_mul(num, num, n3);
        mpz_mul(den, d1, d2); mpz_mul(den, den, d3);
        mpz_gcd(g, num, den);
        mpz_divexact(num, num, g);
        mpz_divexact(den, den, g);
        assert(mpz_fits_ulong_p(num) && mpz_fits_ulong_p(den));
        uint64_t Tn = mpz_get_ui(num), Td = mpz_get_ui(den);
        printf("Test %d: planted %llu^%d * %llu^%d * %llu^%d (T=%llu/%llu)\n",
               t + 1, (unsigned long long)tests[t].q1, tests[t].e1,
               (unsigned long long)tests[t].q2, tests[t].e2,
               (unsigned long long)tests[t].q3, tests[t].e3,
               (unsigned long long)Tn, (unsigned long long)Td);
        Stats st = certify_target(Tn, Td, true);
        assert(st.sols_found >= 1);
        mpz_clears(n1, d1, n2, d2, n3, d3, num, den, g, NULL);
    }
    printf("ALL SELF-TESTS PASSED!\n\n");
}

int main(int argc, char **argv) {
    if (argc == 2 && strcmp(argv[1], "--selftest") == 0) {
        run_selftest();
        return 0;
    }
    if (argc != 3) {
        fprintf(stderr, "Usage: %s A_LO A_HI  (or --selftest)\n", argv[0]);
        return 1;
    }
    int a_lo = atoi(argv[1]);
    int a_hi = atoi(argv[2]);
    assert(a_lo >= 2 && a_hi >= a_lo && a_hi <= 25);

    /* Initial sieve big enough for q1 up to N(a_hi) + 100 */
    uint32_t init_lim = (uint32_t)((1ULL << (a_hi + 1)) + 1000);
    if (init_lim < 100000) init_lim = 100000;
    init_sieve(init_lim);

    printf("Exact k=3 even-core certification (all e1,e2,e3 >= 2, 5 <= q1 < q2 < q3):\n");
    printf("  a |      N |     pairs |    u128_nodes |  gmp_fb | triples | sols | time(s)\n");
    printf("----+--------+-----------+---------------+---------+---------+------+--------\n");

    uint64_t total_sols = 0;
    double t_all = omp_get_wtime();
    for (int a = a_lo; a <= a_hi; ++a) {
        uint64_t N = (1ULL << (a + 1)) - 1;
        double t0 = omp_get_wtime();
        Stats st = certify_target(N + 3, N, false);
        double dt = omp_get_wtime() - t0;
        total_sols += st.sols_found;
        printf(" %2d | %6llu | %9llu | %13llu | %7llu | %7llu | %4llu | %6.3f\n",
               a, (unsigned long long)N,
               (unsigned long long)st.pairs_checked,
               (unsigned long long)st.u128_nodes,
               (unsigned long long)st.gmp_fallbacks,
               (unsigned long long)st.triples_solved,
               (unsigned long long)st.sols_found,
               dt);
        fflush(stdout);
    }
    printf("----+--------+-----------+---------------+---------+---------+------+--------\n");
    printf("DONE a=%d..%d in %.3fs: total solutions = %llu\n",
           a_lo, a_hi, omp_get_wtime() - t_all, (unsigned long long)total_sols);

    free(g_is_comp);
    free(g_primes);
    return 0;
}
