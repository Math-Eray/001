/* Exact 8-thread C survey of ALL powerful cores n <= X with integer R(n) = sigma(n)/usigma(n) >= 2.
 *
 * Uses 100% exact __uint128_t arithmetic (ZERO floating-point pruning) + exact upper-bound
 * subtree pruning + exact binary search for the final prime power (so primes only needed up to X^(1/4)!).
 *
 * Key exact theorems used:
 *   1. For fixed e >= 2, r(p, e) = (p^(e+1)-1)/((p-1)(p^e+1)) is strictly decreasing in p >= 2.
 *   2. For any extension n' = n * prod_{i=1}^r q_i^{e_i} <= X with P[idx] <= q_1 < ... < q_r, e_i >= 2:
 *      - Case r = 1: handled completely by exact binary search over p in [P[idx], floor((X/n)^(1/e))]
 *        for every integer c in [target_c, floor(R(n) * P[idx]/(P[idx]-1))].
 *      - Case r >= 2: necessarily q_1^2 * q_2^2 <= X/n, so q_1 <= (X/n)^(1/4) <= X^(1/4),
 *        and R(n') < R(n) * prod_{j=0}^{max_m-1} P[idx+j]/(P[idx+j]-1).
 *      If this strict upper bound <= target_c, no extension in the subtree can attain an integer >= target_c.
 *
 * Safe without __uint128_t overflow up to X = 10^24 (since num, den <= 20*X and products <= 400*X^2?
 * Wait: check u128 overflow in binary search: num * sigma(p^e) vs c * den * (1 + p^e)!
 * Since num <= 20*n and sigma(p^e) <= 2*p^e, num * sigma(p^e) <= 40 * (n * p^e) <= 40 * X <= 4*10^25 << 3.4*10^38!
 * And in up_num *= P[idx+j], prod P[idx+j] <= sqrt(X/n), so up_num <= 20*n*sqrt(X/n) <= 20*X << 3.4*10^38!).
 *
 * Compile: clang -O3 -Wall -Wextra -pthread a063880_powerful_survey_fast.c -o powerful_survey_fast
 * Usage:   ./powerful_survey_fast X_str [threads=8]
 * Example: ./powerful_survey_fast 100000000000000000000 8   (10^20)
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>
#include <time.h>

typedef __uint128_t u128;

static void print_u128(u128 v) {
    if (v == 0) { putchar('0'); return; }
    char buf[48];
    int n = 0;
    while (v > 0) { buf[n++] = (char)('0' + (int)(v % 10)); v /= 10; }
    while (n > 0) putchar(buf[--n]);
}

static u128 parse_u128(const char *s) {
    u128 v = 0;
    while (*s >= '0' && *s <= '9') { v = v * 10 + (u128)(*s - '0'); s++; }
    return v;
}

static u128 gcd128(u128 a, u128 b) {
    while (b) { u128 t = a % b; a = b; b = t; }
    return a;
}

static uint64_t mulmod64(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)((u128)a * b % m);
}
static uint64_t powmod64(uint64_t a, uint64_t e, uint64_t m) {
    uint64_t r = 1;
    a %= m;
    while (e) {
        if (e & 1) r = mulmod64(r, a, m);
        a = mulmod64(a, a, m);
        e >>= 1;
    }
    return r;
}

/* Deterministic Miller-Rabin for all 64-bit unsigned integers (covers all p <= sqrt(X) for X <= 10^36) */
static int is_prime64(uint64_t n) {
    if (n < 2) return 0;
    static const uint64_t small[] = {2,3,5,7,11,13,17,19,23,29,31,37};
    for (int i = 0; i < 12; i++) {
        if (n == small[i]) return 1;
        if (n % small[i] == 0) return 0;
    }
    uint64_t d = n - 1;
    int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    static const uint64_t bases[] = {2, 325, 9375, 28178, 450775, 9780504, 1795265022};
    for (int i = 0; i < 7; i++) {
        uint64_t a = bases[i] % n;
        if (a == 0) continue;
        uint64_t x = powmod64(a, d, n);
        if (x == 1 || x == n - 1) continue;
        int comp = 1;
        for (int r = 1; r < s; r++) {
            x = mulmod64(x, x, n);
            if (x == n - 1) { comp = 0; break; }
        }
        if (comp) return 0;
    }
    return 1;
}

/* Exact floor(rem^(1/e)) for u128 rem and e >= 2 */
static uint64_t iroot_u128(u128 rem, int e) {
    /* Find upper bound by bit length */
    int bits = 0;
    u128 tmp = rem;
    while (tmp) { tmp >>= 1; bits++; }
    int hi_bits = (bits + e - 1) / e;
    uint64_t lo = 1;
    uint64_t hi = (hi_bits >= 63) ? (uint64_t)-1 : (1ULL << hi_bits);
    while (lo < hi) {
        uint64_t mid = lo + ((hi - lo + 1) >> 1);
        /* Check if mid^e <= rem without overflow */
        u128 pw = 1;
        int ok = 1;
        for (int i = 0; i < e; i++) {
            if (pw > rem / mid) { ok = 0; break; }
            pw *= mid;
        }
        if (ok) lo = mid;
        else hi = mid - 1;
    }
    return lo;
}

static u128 pow_u128(uint64_t p, int e) {
    u128 r = 1;
    for (int i = 0; i < e; i++) r *= p;
    return r;
}

static u128 sigma_pe(uint64_t p, int e) {
    /* (p^(e+1) - 1) / (p - 1) = 1 + p + ... + p^e without overflow */
    u128 s = 1, pw = 1;
    for (int i = 0; i < e; i++) {
        pw *= p;
        s += pw;
    }
    return s;
}

static uint32_t *P = NULL;
static int NP = 0;
static u128 X_LIM;

static void init_primes(uint64_t lim) {
    char *comp = calloc(lim + 1, 1);
    for (uint64_t i = 2; i * i <= lim; i++) {
        if (!comp[i]) {
            for (uint64_t j = i * i; j <= lim; j += i) comp[j] = 1;
        }
    }
    int cnt = 0;
    for (uint64_t i = 2; i <= lim; i++) if (!comp[i]) cnt++;
    P = malloc((size_t)(cnt + 16) * sizeof(uint32_t));
    for (uint64_t i = 2; i <= lim; i++) if (!comp[i]) P[NP++] = (uint32_t)i;
    free(comp);
}

static pthread_mutex_t out_mtx = PTHREAD_MUTEX_INITIALIZER;
static uint64_t total_nodes = 0;
static int total_sols = 0;

static void record_sol(u128 n, u128 c) {
    pthread_mutex_lock(&out_mtx);
    total_sols++;
    printf("  [FOUND] R = ");
    print_u128(c);
    printf(", core n = ");
    print_u128(n);
    printf("\n");
    fflush(stdout);
    pthread_mutex_unlock(&out_mtx);
}

/* Check all 1-prime-power extensions n * p^e <= X_LIM with p >= min_p, e >= 2,
 * attaining an integer R(n * p^e) = c >= target_c. */
static void check_single_ext(u128 n, u128 num, u128 den, uint64_t min_p, u128 target_c) {
    u128 rem = X_LIM / n;
    if (rem < (u128)min_p * min_p) return;

    /* Max integer c reachable by 1 prime >= min_p: R(n) * min_p / (min_p - 1) > c */
    u128 max_num = num * min_p;
    u128 max_den = den * (min_p - 1);
    if (max_num <= target_c * max_den) return;
    u128 c_hi = (max_num - 1) / max_den;

    for (u128 c = target_c; c <= c_hi; c++) {
        /* Need num * sigma(p^e) == c * den * (1 + p^e)
         * Reduce target ratio T = (c * den) / num = u / v */
        u128 u = c * den;
        u128 v = num;
        u128 g = gcd128(u, v);
        u /= g; v /= g;
        /* Since r(p, e) < p/(p-1), we need p/(p-1) > u/v => p*(u - v) < u => p <= (u - 1)/(u - v) */
        if (u <= v) continue;
        u128 p_cap_ratio = (u - 1) / (u - v);
        if (p_cap_ratio < min_p) continue;

        /* Loop over exponents e >= 2 while min_p^e <= rem */
        u128 min_pe = (u128)min_p * min_p;
        for (int e = 2; ; e++) {
            uint64_t hi_root = iroot_u128(rem, e);
            uint64_t hi = (p_cap_ratio < hi_root) ? (uint64_t)p_cap_ratio : hi_root;
            if (hi < min_p) break;

            /* Binary search p in [min_p, hi] for v * sigma(p^e) == u * (1 + p^e).
             * Since sigma(p^e)/(1 + p^e) is strictly decreasing in p:
             *   v * sigma(p^e) > u * (1 + p^e)  => p too small -> lo = mid + 1
             *   v * sigma(p^e) < u * (1 + p^e)  => p too large -> hi = mid - 1 */
            uint64_t lo = min_p;
            while (lo <= hi) {
                uint64_t mid = lo + ((hi - lo) >> 1);
                u128 pe = pow_u128(mid, e);
                u128 lhs = v * sigma_pe(mid, e);
                u128 rhs = u * (1 + pe);
                if (lhs == rhs) {
                    if (is_prime64(mid)) {
                        record_sol(n * pe, c);
                    }
                    break;
                } else if (lhs > rhs) {
                    lo = mid + 1;
                } else {
                    if (mid == 0) break;
                    hi = mid - 1;
                }
            }

            if (min_pe > rem / min_p) break;
            min_pe *= min_p;
        }
    }
}

static void dfs(int idx, u128 n, u128 num, u128 den, uint64_t *local_nodes) {
    (*local_nodes)++;
    /* Every nonempty core n' is checked exactly once as a 1-prime extension of its prefix! */

    u128 target_c = (num / den < 2) ? 2 : (num / den + 1);
    u128 rem = X_LIM / n;
    if (idx >= NP) return;
    uint64_t p0 = P[idx];
    if (rem < (u128)p0 * p0) return;

    /* Exact upper bound on R(n') over all extensions starting from idx */
    u128 rtmp = rem;
    u128 up_num = num, up_den = den;
    int max_m = 0;
    for (int j = idx; j < NP; j++) {
        u128 p2 = (u128)P[j] * P[j];
        if (rtmp < p2) break;
        rtmp /= p2;
        up_num *= P[j];
        up_den *= (P[j] - 1);
        /* Periodic gcd to prevent any u128 growth */
        if ((max_m & 3) == 3) {
            u128 g = gcd128(up_num, up_den);
            up_num /= g; up_den /= g;
        }
        max_m++;
    }
    if (max_m == 0) return;
    if (up_num <= target_c * up_den) return; /* 100% exact prune! */

    /* Case 1: Single extra prime power (handles all large primes up to sqrt(X/n) in O(log X)!) */
    check_single_ext(n, num, den, p0, target_c);
    if (max_m == 1) return;

    /* Case 2: At least 2 extra prime powers => first extra prime P[j] must satisfy P[j]^2 * P[j+1]^2 <= rem */
    for (int j = idx; j + 1 < NP; j++) {
        uint64_t p = P[j];
        u128 next_p2 = (u128)P[j + 1] * P[j + 1];
        if ((u128)p * p > rem / next_p2) break;

        /* Quick suffix upper-bound prune starting from j (monotone decreasing in j!) */
        u128 rt2 = rem;
        u128 un2 = num, ud2 = den;
        int mm = 0;
        for (int t = j; t < NP; t++) {
            u128 q2 = (u128)P[t] * P[t];
            if (rt2 < q2) break;
            rt2 /= q2;
            un2 *= P[t];
            ud2 *= (P[t] - 1);
            if ((mm & 3) == 3) { u128 g = gcd128(un2, ud2); un2 /= g; ud2 /= g; }
            mm++;
        }
        if (mm < 2 || un2 <= target_c * ud2) break; /* Since P[j] increases, all later j are even smaller! */

        u128 pe = (u128)p * p;
        u128 sig = 1 + p + pe;
        for (;;) {
            if (pe > rem / next_p2) break;
            u128 nnum = num * sig;
            u128 nden = den * (1 + pe);
            u128 g = gcd128(nnum, nden);
            nnum /= g; nden /= g;
            dfs(j + 1, n * pe, nnum, nden, local_nodes);

            if (pe > rem / p) break;
            pe *= p;
            sig += pe;
        }
    }
}

/* Parallel top-level task list (split at depth 1: (first prime j, exponent e)) */
typedef struct {
    int next_idx;
    u128 n, num, den;
} Task;

static Task *tasks = NULL;
static int n_tasks = 0, next_task = 0;
static pthread_mutex_t task_mtx = PTHREAD_MUTEX_INITIALIZER;

static void *worker(void *arg) {
    (void)arg;
    uint64_t local_nodes = 0;
    while (1) {
        pthread_mutex_lock(&task_mtx);
        int tid = next_task++;
        pthread_mutex_unlock(&task_mtx);
        if (tid >= n_tasks) break;
        dfs(tasks[tid].next_idx, tasks[tid].n, tasks[tid].num, tasks[tid].den, &local_nodes);
    }
    pthread_mutex_lock(&out_mtx);
    total_nodes += local_nodes;
    pthread_mutex_unlock(&out_mtx);
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        printf("Usage: %s X_integer [threads=8]\n", argv[0]);
        return 1;
    }
    X_LIM = parse_u128(argv[1]);
    int nthreads = (argc >= 3) ? atoi(argv[2]) : 8;

    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);

    uint64_t p_lim = iroot_u128(X_LIM, 4) + 1000;
    if (p_lim < 10000) p_lim = 10000;
    init_primes(p_lim);

    printf("Exact pruned powerful-core survey up to X = ");
    print_u128(X_LIM);
    printf(" (primes <= %llu: %d primes, %d threads)\n",
           (unsigned long long)p_lim, NP, nthreads);

    /* Single-prime powerful numbers p^e <= X_LIM cannot have R(p^e) >= 2 (since r(p,e) < 2 for all p >= 2).
     * Still run check_single_ext at root for 100% completeness! */
    check_single_ext(1, 1, 1, 2, 2);

    /* Generate depth-1 tasks for >= 2 prime powers */
    int cap = 4096;
    tasks = malloc((size_t)cap * sizeof(Task));
    for (int j = 0; j + 1 < NP; j++) {
        uint64_t p = P[j];
        u128 next_p2 = (u128)P[j + 1] * P[j + 1];
        if ((u128)p * p > X_LIM / next_p2) break;

        /* Check if suffix starting at P[j] can reach R >= 2 */
        u128 rt = X_LIM, un = 1, ud = 1;
        int mm = 0;
        for (int t = j; t < NP; t++) {
            u128 q2 = (u128)P[t] * P[t];
            if (rt < q2) break;
            rt /= q2;
            un *= P[t]; ud *= (P[t] - 1);
            if ((mm & 3) == 3) { u128 g = gcd128(un, ud); un /= g; ud /= g; }
            mm++;
        }
        if (mm < 2 || un <= 2 * ud) break;

        u128 pe = (u128)p * p;
        u128 sig = 1 + p + pe;
        for (;;) {
            if (pe > X_LIM / next_p2) break;
            u128 g = gcd128(sig, 1 + pe);
            if (n_tasks >= cap) { cap *= 2; tasks = realloc(tasks, (size_t)cap * sizeof(Task)); }
            tasks[n_tasks++] = (Task){j + 1, pe, sig / g, (1 + pe) / g};
            if (pe > X_LIM / p) break;
            pe *= p;
            sig += pe;
        }
    }

    printf("Generated %d top-level branches...\n", n_tasks);
    fflush(stdout);

    pthread_t *th = malloc((size_t)nthreads * sizeof(pthread_t));
    for (int t = 0; t < nthreads; t++) pthread_create(&th[t], NULL, worker, NULL);
    for (int t = 0; t < nthreads; t++) pthread_join(th[t], NULL);
    free(th);

    clock_gettime(CLOCK_MONOTONIC, &ts1);
    double dt = (ts1.tv_sec - ts0.tv_sec) + 1e-9 * (ts1.tv_nsec - ts0.tv_nsec);
    printf("COMPLETE in %.2fs: nodes=%llu, solutions_found=%d\n",
           dt, (unsigned long long)total_nodes, total_sols);
    free(tasks);
    free(P);
    return 0;
}
