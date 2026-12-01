/*
 * Fast modular sieve for ghost fixed points f(rho^sigma) = rho in (3,4)
 * where rho = T - 1/T = (s^2 - t^2)/(s*t), gcd(s,t) = 1.
 * Checks necessary divisibility conditions s | d and t | c (Lemma G2)
 * using 128-bit modular arithmetic, printing surviving candidates for exact
 * arbitrary-precision verification of the cubic equation.
 *
 * Build & run: gcc -O3 ghost_search_fast.c -o ghost_search_fast && ./ghost_search_fast 10000
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>

static uint64_t gcd64(uint64_t a, uint64_t b) {
    while (b) { uint64_t t = a % b; a = b; b = t; }
    return a;
}

static int check_rep(const uint64_t *a, int len, uint64_t s, uint64_t t,
                     uint64_t *sd_hit, uint64_t *tc_hit) {
    if (len < 2) return 0;
    uint64_t pm_s = 1 % s, p_s = a[0] % s, qm_s = 0, q_s = 1 % s;
    uint64_t pm_t = 1 % t, p_t = a[0] % t, qm_t = 0, q_t = 1 % t;
    uint64_t c_s = 0, d_s = 1 % s;
    uint64_t c_t = 0, d_t = 1 % t;

    for (int i = 0; i < len - 1; i++) {
        uint64_t nc_s = ((__uint128_t)c_s * p_s + (__uint128_t)d_s * q_s) % s;
        uint64_t nd_s = ((__uint128_t)c_s * q_s) % s;
        c_s = nc_s; d_s = nd_s;

        uint64_t nc_t = ((__uint128_t)c_t * p_t + (__uint128_t)d_t * q_t) % t;
        uint64_t nd_t = ((__uint128_t)c_t * q_t) % t;
        c_t = nc_t; d_t = nd_t;

        if (i + 1 < len - 1) {
            uint64_t x = a[i + 1];
            uint64_t np_s = ((__uint128_t)(x % s) * p_s + pm_s) % s;
            uint64_t nq_s = ((__uint128_t)(x % s) * q_s + qm_s) % s;
            pm_s = p_s; p_s = np_s; qm_s = q_s; q_s = nq_s;

            uint64_t np_t = ((__uint128_t)(x % t) * p_t + pm_t) % t;
            uint64_t nq_t = ((__uint128_t)(x % t) * q_t + qm_t) % t;
            pm_t = p_t; p_t = np_t; qm_t = q_t; q_t = nq_t;
        }
    }
    int u = (d_s == 0);
    int v = (c_t == 0);
    *sd_hit += u;
    *tc_hit += v;
    return u && v;
}

int main(int argc, char **argv) {
    int N = (argc > 1) ? atoi(argv[1]) : 10000;
    uint64_t cnt = 0, sd = 0, tc = 0, both = 0;
    uint64_t cf[128], alt[128];

    for (uint64_t t = 1; t <= (uint64_t)N; t++) {
        uint64_t s_lo = (uint64_t)(3.3027 * t);
        if (s_lo < 1) s_lo = 1;
        uint64_t s_hi = (uint64_t)(4.2361 * t) + 2;
        for (uint64_t s = s_lo; s <= s_hi; s++) {
            if (gcd64(s, t) != 1) continue;
            uint64_t num = s * s - t * t;
            uint64_t den = s * t;
            if (num <= 3 * den || num >= 4 * den) continue;
            uint64_t n = num, d = den;
            int len = 0;
            while (d) {
                cf[len++] = n / d;
                uint64_t r = n % d;
                n = d; d = r;
            }
            if (len >= 2) {
                cnt++;
                if (check_rep(cf, len, s, t, &sd, &tc)) {
                    both++;
                    printf("CAND %llu %llu 0", (unsigned long long)s, (unsigned long long)t);
                    for (int k = 0; k < len; k++) printf(" %llu", (unsigned long long)cf[k]);
                    printf("\n");
                }
            }
            if (len >= 1 && cf[len - 1] > 1) {
                for (int k = 0; k < len - 1; k++) alt[k] = cf[k];
                alt[len - 1] = cf[len - 1] - 1;
                alt[len] = 1;
                cnt++;
                if (check_rep(alt, len + 1, s, t, &sd, &tc)) {
                    both++;
                    printf("CAND %llu %llu 1", (unsigned long long)s, (unsigned long long)t);
                    for (int k = 0; k < len + 1; k++) printf(" %llu", (unsigned long long)alt[k]);
                    printf("\n");
                }
            }
        }
    }
    fprintf(stderr, "t<=%d: cnt=%llu, s|d=%llu, t|c=%llu, both=%llu\n",
            N, (unsigned long long)cnt, (unsigned long long)sd,
            (unsigned long long)tc, (unsigned long long)both);
    return 0;
}
