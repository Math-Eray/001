/*
 * a370630_explore.c
 *
 * Fast computation and statistical exploration of OEIS A370630:
 *   Lexicographically earliest sequence of distinct positive integers such that
 *   the Zeckendorf expansions of two consecutive terms have exactly one common term.
 *
 * Uses a 64-bit unused bitset for cache-friendly scanning.
 *
 * Compile & run:
 *   gcc -O3 scripts/a370630_explore.c -o /tmp/a370630_explore && /tmp/a370630_explore 1000000
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

static const int OEIS_67[67] = {
    1, 4, 3, 11, 8, 9, 6, 5, 7, 2, 10, 12, 14, 13, 15, 16, 18, 17, 20, 23,
    21, 22, 19, 25, 26, 24, 27, 29, 28, 30, 35, 33, 37, 32, 38, 34, 36, 31,
    41, 42, 39, 43, 47, 40, 44, 48, 45, 49, 46, 52, 60, 53, 56, 51, 58, 50,
    59, 55, 57, 54, 61, 63, 62, 64, 68, 65, 69
};

int main(int argc, char **argv) {
    int N = (argc > 1) ? atoi(argv[1]) : 1000000;
    if (N < 100) N = 100;
    int M = N + N / 2 + 200000;

    uint64_t fib[90];
    fib[0] = 0;
    fib[1] = 1;
    int nf = 2;
    while (fib[nf - 1] <= (uint64_t)M) {
        fib[nf] = fib[nf - 1] + fib[nf - 2];
        nf++;
    }

    uint64_t *z = (uint64_t *)calloc((size_t)M + 1, sizeof(uint64_t));
    if (!z) { fprintf(stderr, "OOM\n"); return 1; }
    int k = 2; /* fib[2] = 1 */
    for (int m = 1; m <= M; m++) {
        while (fib[k + 1] <= (uint64_t)m) k++;
        z[m] = (1ULL << (k - 2)) | z[m - fib[k]];
    }

    int nw = (M >> 6) + 2;
    uint64_t *avail = (uint64_t *)malloc((size_t)nw * sizeof(uint64_t));
    int *seq = (int *)malloc(((size_t)N + 1) * sizeof(int));
    int *inv = (int *)calloc((size_t)M + 1, sizeof(int));
    if (!avail || !seq || !inv) { fprintf(stderr, "OOM\n"); return 1; }

    for (int w = 0; w < nw; w++) avail[w] = ~0ULL;
    avail[0] &= ~3ULL; /* 0 unused/invalid, 1 used as a(1) */

    seq[1] = 1;
    inv[1] = 1;
    int min_w = 0;
    int max_s = 1;
    int fixed_pts = 1;
    int pc_count = 1;
    int last_pc = 1;

    for (int n = 2; n <= N; n++) {
        uint64_t pz = z[seq[n - 1]];
        while (min_w < nw && avail[min_w] == 0) min_w++;
        int found = 0;
        for (int w = min_w; w < nw; w++) {
            uint64_t bits = avail[w];
            if (!bits) continue;
            int base = w << 6;
            while (bits) {
                int b = __builtin_ctzll(bits);
                int x = base + b;
                uint64_t c = pz & z[x];
                if (c && (c & (c - 1)) == 0) {
                    seq[n] = x;
                    inv[x] = n;
                    avail[w] &= ~(1ULL << b);
                    if (x > max_s) max_s = x;
                    if (x == n) fixed_pts++;
                    if (max_s == n) { pc_count++; last_pc = n; }
                    found = 1;
                    break;
                }
                bits &= bits - 1;
            }
            if (found) break;
        }
        if (!found) {
            fprintf(stderr, "Exceeded buffer M=%d at n=%d\n", M, n);
            return 1;
        }
    }

    /* Verify against OEIS A370630 first 67 terms */
    for (int i = 0; i < 67; i++) {
        if (seq[i + 1] != OEIS_67[i]) {
            fprintf(stderr, "OEIS mismatch at n=%d: got %d expected %d\n",
                    i + 1, seq[i + 1], OEIS_67[i]);
            return 1;
        }
    }

    while (min_w < nw && avail[min_w] == 0) min_w++;
    int min_u = (min_w << 6) + __builtin_ctzll(avail[min_w]);

    printf("[OK] Verified first 67 terms against OEIS A370630.\n");
    printf("N = %d | min_unused = %d | max_seen = %d\n", N, min_u, max_s);
    printf("Fixed points (a(n) = n) <= N: %d\n", fixed_pts);
    printf("Prefix-complete points ({a(1)..a(n)} = {1..n}) <= N: %d (last = %d)\n\n",
           pc_count, last_pc);

    printf("Fibonacci shells [F_k, F_{k+1}-1]:\n");
    printf("  k      F_k   pos(F_k)  pos/F_k  min(a/n)  max(a/n)  max_lag/F_k  max_lead/F_k\n");
    for (int j = 10; j < nf - 1 && fib[j + 1] <= (uint64_t)N; j++) {
        int lo = (int)fib[j];
        int hi = (int)fib[j + 1] - 1;
        double minr = 1e9, maxr = 0.0;
        int maxlag = 0, maxlead = 0;
        for (int n = lo; n <= hi; n++) {
            double r = (double)seq[n] / (double)n;
            if (r < minr) minr = r;
            if (r > maxr) maxr = r;
            if (n - seq[n] > maxlag) maxlag = n - seq[n];
            if (seq[n] - n > maxlead) maxlead = seq[n] - n;
        }
        printf(" %2d %8d %10d  %.6f  %.6f  %.6f   %.6f      %.6f\n",
               j, lo, inv[lo], (double)inv[lo] / (double)lo, minr, maxr,
               (double)maxlag / (double)lo, (double)maxlead / (double)lo);
    }

    printf("\nFibonacci numbers F_k appearance positions (k=2..%d):\n", nf - 1);
    for (int j = 2; j < nf && fib[j] < (uint64_t)min_u; j++) {
        int pos = inv[fib[j]];
        printf("  F_%2d = %7llu -> pos %7d (pos/F_k = %.6f, diff = %+d)\n",
               j, (unsigned long long)fib[j], pos, (double)pos / (double)fib[j],
               pos - (int)fib[j]);
    }

    /* Cycle structure on orbits starting in 1..100000 */
    int trace_cap = (N < 100000) ? N : 100000;
    uint8_t *vis = (uint8_t *)calloc((size_t)N + 1, sizeof(uint8_t));
    int n_cycles = 0, max_cyc = 0, cyc_fixed = 0, escaped = 0;
    for (int s = 1; s <= trace_cap; s++) {
        if (vis[s]) continue;
        int cur = s, len = 0;
        while (cur <= N && !vis[cur]) {
            vis[cur] = 1;
            cur = seq[cur];
            len++;
            if (cur == s) break;
        }
        if (cur == s) {
            n_cycles++;
            if (len == 1) cyc_fixed++;
            if (len > max_cyc) max_cyc = len;
        } else {
            escaped++;
        }
    }
    printf("\nOrbits starting in 1..%d (traced within <= %d): closed=%d (fixed=%d, max_len=%d), escaped/merged=%d\n",
           trace_cap, N, n_cycles, cyc_fixed, max_cyc, escaped);

    printf("First 25 fixed points: ");
    int shown = 0;
    for (int n = 1; n <= N && shown < 25; n++) {
        if (seq[n] == n) {
            printf("%d ", n);
            shown++;
        }
    }
    printf("\n");

    free(vis);
    free(z);
    free(avail);
    free(seq);
    free(inv);
    return 0;
}
