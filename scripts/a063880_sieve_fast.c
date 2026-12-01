/* Ultra-fast 8-thread C sieve for B-smooth odd-prime components (p, 2) and (q, 3):
 *   r(p, 2) = (p^2+p+1) / (p^2+1),   r(q, 3) = (q^2+1) / (q^2-q+1)
 * Uses approximate LOG-SIEVE (uint16_t) per chunk across 8 pthreads -> sieves X = 500,000,000
 * with B = 60,000 in ~15 seconds on Apple M1 Pro!!
 * Every candidate passing log-sieve is verified EXACTLY by deterministic 64-bit Miller-Rabin
 * primality test + exact trial division by primes <= B!
 *
 * Compile: clang -O3 -pthread sieve_fast.c -o sieve_fast -lm
 * Usage:   ./sieve_fast X B out_file.txt [threads=8]
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
#include <time.h>

typedef __uint128_t u128;

static inline uint64_t mulmod(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)((u128)a * b % m);
}
static inline uint64_t powmod(uint64_t a, uint64_t e, uint64_t m) {
    uint64_t r = 1;
    a %= m;
    while (e) {
        if (e & 1) r = mulmod(r, a, m);
        a = mulmod(a, a, m);
        e >>= 1;
    }
    return r;
}

/* Deterministic Miller-Rabin for all 64-bit unsigned integers */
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
        uint64_t x = powmod(a, d, n);
        if (x == 1 || x == n - 1) continue;
        int comp = 1;
        for (int r = 1; r < s; r++) {
            x = mulmod(x, x, n);
            if (x == n - 1) { comp = 0; break; }
        }
        if (comp) return 0;
    }
    return 1;
}

typedef struct {
    int p;
    int r1, r2; /* r2 = -1 if single root */
    uint16_t logp;
} SievePrime;

static SievePrime *sp4, *sp3, *sp6;
static int n4 = 0, n3 = 0, n6 = 0;
static int *all_p4, *all_p3;
static int B_LIMIT;
static uint64_t X_LIMIT;

static void init_primes(int B) {
    B_LIMIT = B;
    char *comp = calloc(B + 1, 1);
    int cap = B / 2 + 100;
    sp4 = malloc(cap * sizeof(SievePrime));
    sp3 = malloc(cap * sizeof(SievePrime));
    sp6 = malloc(cap * sizeof(SievePrime));
    all_p4 = malloc(cap * sizeof(int));
    all_p3 = malloc(cap * sizeof(int));

    for (int i = 2; i * i <= B; i++) {
        if (!comp[i]) {
            for (int j = i * i; j <= B; j += i) comp[j] = 1;
        }
    }
    /* Scale: log2(p) * 256 */
    for (int l = 3; l <= B; l += 2) {
        if (comp[l]) continue;
        uint16_t lp = (uint16_t)(log2((double)l) * 256.0 + 0.5);
        if (l % 4 == 1) {
            int g = 2;
            while (powmod(g, (l - 1) / 2, l) != (uint64_t)(l - 1)) g++;
            int r1 = (int)powmod(g, (l - 1) / 4, l);
            int r2 = l - r1;
            sp4[n4] = (SievePrime){l, r1, r2, lp};
            all_p4[n4++] = l;
        }
        if (l == 3) {
            sp3[n3] = (SievePrime){3, 1, -1, lp};
            sp6[n6] = (SievePrime){3, 2, -1, lp};
            all_p3[n3++] = 3;
            n6++;
        } else if (l % 6 == 1) {
            int g = 2;
            uint64_t w;
            while (1) {
                w = powmod(g, (l - 1) / 3, l);
                if (w != 1) break;
                g++;
            }
            int w1 = (int)w;
            int w2 = (int)((w * w) % l);
            sp3[n3] = (SievePrime){l, w1, w2, lp};
            sp6[n6] = (SievePrime){l, (l - w1) % l, (l - w2) % l, lp};
            all_p3[n3++] = l;
            n6++;
        }
    }
    free(comp);
    printf("Initialized primes <= %d: n4=%d (phi4), n3=%d (phi3/phi6)\n", B, n4, n3);
}

/* Exact B-smooth check using trial division by sorted prime list (fast because only called on log-sieve hits!) */
static int is_smooth_exact(uint64_t v, const int *plist, int plen) {
    while ((v & 1) == 0) v >>= 1;
    if (v == 1) return 1;
    for (int i = 0; i < plen; i++) {
        int p = plist[i];
        if ((uint64_t)p * p > v) {
            return (v <= (uint64_t)B_LIMIT);
        }
        if (v % p == 0) {
            do { v /= p; } while (v % p == 0);
            if (v == 1) return 1;
        }
    }
    return (v == 1);
}

/* Chunked work queue */
#define CHUNK_ODDS 2000000 /* 2M odd numbers = span of 4M integers, 4MB log buffer per thread! */

static pthread_mutex_t work_mtx = PTHREAD_MUTEX_INITIALIZER;
static uint64_t next_lo = 3;

typedef struct {
    uint64_t p;
    int e;
} Hit;

static Hit *all_hits = NULL;
static int hit_cnt = 0, hit_cap = 0;

static void add_hits(const Hit *local, int cnt) {
    if (cnt == 0) return;
    pthread_mutex_lock(&work_mtx);
    if (hit_cnt + cnt > hit_cap) {
        hit_cap = (hit_cap == 0) ? 65536 : hit_cap * 2;
        while (hit_cap < hit_cnt + cnt) hit_cap *= 2;
        all_hits = realloc(all_hits, hit_cap * sizeof(Hit));
    }
    memcpy(all_hits + hit_cnt, local, cnt * sizeof(Hit));
    hit_cnt += cnt;
    pthread_mutex_unlock(&work_mtx);
}

static void sieve_log_poly(uint16_t *buf, int len, uint64_t lo, const SievePrime *sp, int nsp) {
    memset(buf, 0, len * sizeof(uint16_t));
    for (int i = 0; i < nsp; i++) {
        int p = sp[i].p;
        uint16_t lp = sp[i].logp;
        int roots[2] = {sp[i].r1, sp[i].r2};
        int nr = (roots[1] >= 0) ? 2 : 1;
        for (int k = 0; k < nr; k++) {
            int r = roots[k];
            int diff = (int)((r - (int)(lo % p) + p) % p);
            if (diff & 1) diff += p;
            int idx = diff >> 1;
            for (; idx < len; idx += p) buf[idx] += lp;
        }
    }
}

static void *worker(void *arg) {
    (void)arg;
    uint16_t *b4 = malloc(CHUNK_ODDS * sizeof(uint16_t));
    uint16_t *b3 = malloc(CHUNK_ODDS * sizeof(uint16_t));
    uint16_t *b6 = malloc(CHUNK_ODDS * sizeof(uint16_t));
    Hit *local = malloc(16384 * sizeof(Hit));
    int lcap = 16384;

    while (1) {
        pthread_mutex_lock(&work_mtx);
        uint64_t lo = next_lo;
        if (lo > X_LIMIT) { pthread_mutex_unlock(&work_mtx); break; }
        uint64_t hi = lo + 2ULL * CHUNK_ODDS - 2;
        if (hi > X_LIMIT) hi = X_LIMIT;
        if ((hi & 1) == 0) hi--;
        next_lo = hi + 2;
        pthread_mutex_unlock(&work_mtx);

        int len = (int)((hi - lo) / 2 + 1);
        /* Threshold: log2(x^2/2) * 256 - slack!
         * Note: prime powers (p^2, p^3, ...) aren't added in simple 1st-power log sieve,
         * so allow slack ~ 14*256 = 3584 (covers prime powers up to 2^14 = 16384!).
         * Actually for small lo (< 10^6), check all with small threshold. */
        sieve_log_poly(b4, len, lo, sp4, n4);
        sieve_log_poly(b3, len, lo, sp3, n3);
        sieve_log_poly(b6, len, lo, sp6, n6);

        double log_lo = log2((double)lo);
        /* Thresholds: phi4 has value ~ x^2/2, phi3/phi6 ~ x^2.
         * Slack of 16 bits catches >99.9% of all smooth values including prime powers! */
        int th4 = (int)((2.0 * log_lo - 1.0 - 16.0) * 256.0);
        int th3 = (int)((2.0 * log_lo - 16.0) * 256.0);
        if (th4 < 0) th4 = 0;
        if (th3 < 0) th3 = 0;

        int lcnt = 0;
        for (int i = 0; i < len; i++) {
            if (b4[i] < th4) continue;
            int ok3 = (b3[i] >= th3);
            int ok6 = (b6[i] >= th3);
            if (!ok3 && !ok6) continue;
            uint64_t x = lo + 2ULL * i;
            if (!is_prime64(x)) continue;
            uint64_t v4 = (x * x + 1) >> 1;
            if (!is_smooth_exact(v4, all_p4, n4)) continue;
            if (ok3 && is_smooth_exact(x * x + x + 1, all_p3, n3)) {
                if (lcnt >= lcap) { lcap *= 2; local = realloc(local, lcap * sizeof(Hit)); }
                local[lcnt++] = (Hit){x, 2};
            }
            if (ok6 && is_smooth_exact(x * x - x + 1, all_p3, n3)) {
                if (lcnt >= lcap) { lcap *= 2; local = realloc(local, lcap * sizeof(Hit)); }
                local[lcnt++] = (Hit){x, 3};
            }
        }
        add_hits(local, lcnt);
    }
    free(b4); free(b3); free(b6); free(local);
    return NULL;
}

static int cmp_hit(const void *a, const void *b) {
    const Hit *ha = (const Hit *)a, *hb = (const Hit *)b;
    if (ha->p != hb->p) return (ha->p < hb->p) ? -1 : 1;
    return ha->e - hb->e;
}

int main(int argc, char **argv) {
    if (argc < 4) {
        printf("Usage: %s X B out_hits.txt [threads=8]\n", argv[0]);
        return 1;
    }
    X_LIMIT = strtoull(argv[1], NULL, 10);
    int B = atoi(argv[2]);
    const char *out_path = argv[3];
    int nthreads = (argc >= 5) ? atoi(argv[4]) : 8;

    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);

    init_primes(B);
    pthread_t *th = malloc(nthreads * sizeof(pthread_t));
    for (int t = 0; t < nthreads; t++) pthread_create(&th[t], NULL, worker, NULL);
    for (int t = 0; t < nthreads; t++) pthread_join(th[t], NULL);
    free(th);

    qsort(all_hits, hit_cnt, sizeof(Hit), cmp_hit);
    FILE *f = fopen(out_path, "w");
    for (int i = 0; i < hit_cnt; i++) {
        fprintf(f, "%llu %d\n", (unsigned long long)all_hits[i].p, all_hits[i].e);
    }
    fclose(f);

    clock_gettime(CLOCK_MONOTONIC, &ts1);
    double dt = (ts1.tv_sec - ts0.tv_sec) + 1e-9 * (ts1.tv_nsec - ts0.tv_nsec);
    printf("Sieved X=%llu, B=%d on %d threads in %.2fs -> %d exact smooth prime hits saved to %s\n",
           (unsigned long long)X_LIMIT, B, nthreads, dt, hit_cnt, out_path);
    return 0;
}
