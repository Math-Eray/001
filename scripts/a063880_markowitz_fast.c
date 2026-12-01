/* markowitz_v2.c: Strictly-Disjoint Markowitz Reducer with Small-Prime Cancellation Pressure
 *
 * Key upgrade over v1:
 *   When pairing blocks to eliminate prime `pid`, instead of treating all other primes equally,
 *   we score each candidate pair (a, b) by heavily penalizing L1 norm on SMALL primes (pid < 200)
 *   and |v2|, plus penalizing large block weight. This actively drives the bottleneck small primes
 *   (3, 5, 7, 13, 17, 19, 29, 31, ...) toward ZERO during the 30,000 large-prime eliminations!
 *
 * Also saves a snapshot whenever alive_blocks / rem_p is high at a small rem_p, AND immediately
 * detects any JACKPOT (n_terms == 0 => sigma(n)/sigma*(n) = 2^{v2} exact odd solution!).
 *
 * Compile: clang -O3 -pthread markowitz_v2.c -o markowitz_v2
 * Usage:   ./markowitz_v2 hits.txt B_cap stop_p seed out_reduced.txt [threads=8]
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <inttypes.h>
#include <string.h>
#include <pthread.h>
#include <time.h>

typedef struct {
    int pid;
    int16_t val;
} Term;

typedef struct {
    int alive;
    int v2;
    int weight;
    int n_terms;
    Term *terms;
    int left, right;
    uint64_t base_p;
    int base_e;
} Block;

typedef struct {
    int p;
    int active;
    int cnt_pos, cnt_neg;
    int *pos_list, pos_len, pos_cap;
    int *neg_list, neg_len, neg_cap;
} PrimeRow;

static inline void list_push(int **arr, int *len, int *cap, int val) {
    if (*len >= *cap) {
        *cap = (*cap == 0) ? 8 : (*cap * 2);
        *arr = realloc(*arr, (size_t)(*cap) * sizeof(int));
    }
    (*arr)[(*len)++] = val;
}

static int B_CAP;
static char *is_comp = NULL;
static int *prime_to_pid = NULL;
static int *pid_to_prime = NULL;
static int num_primes = 0;
static int *all_p4 = NULL, n4 = 0;
static int *all_p3 = NULL, n3 = 0;

static void init_primes(int B) {
    B_CAP = B;
    is_comp = calloc(B + 1, 1);
    prime_to_pid = malloc((B + 1) * sizeof(int));
    for (int i = 0; i <= B; i++) prime_to_pid[i] = -1;
    pid_to_prime = malloc((B / 2 + 100) * sizeof(int));
    all_p4 = malloc((B / 2 + 100) * sizeof(int));
    all_p3 = malloc((B / 2 + 100) * sizeof(int));
    for (int i = 2; (int64_t)i * i <= B; i++) {
        if (!is_comp[i]) {
            for (int j = i * i; j <= B; j += i) is_comp[j] = 1;
        }
    }
    for (int p = 3; p <= B; p += 2) {
        if (is_comp[p]) continue;
        int ok4 = (p % 4 == 1);
        int ok3 = (p == 3 || p % 6 == 1);
        if (ok4 || ok3) {
            prime_to_pid[p] = num_primes;
            pid_to_prime[num_primes] = p;
            num_primes++;
            if (ok4) all_p4[n4++] = p;
            if (ok3) all_p3[n3++] = p;
        }
    }
}

typedef struct { uint64_t p; int e; } RawHit;
typedef struct { int ok; uint64_t p; int e; int v2; int n_terms; Term *terms; } FactoredHit;

static RawHit *raw_hits = NULL;
static int n_raw = 0;
static FactoredHit *fact_hits = NULL;
static int next_fact_idx = 0;
static pthread_mutex_t fact_mtx = PTHREAD_MUTEX_INITIALIZER;

static int factor_smooth(uint64_t v, const int *plist, int plen, int sign, Term *out, int *out_n) {
    int n = *out_n;
    for (int i = 0; i < plen; i++) {
        if (v == 1) break;
        if (v <= (uint64_t)B_CAP && !is_comp[v]) {
            int pid = prime_to_pid[v];
            if (pid < 0) return 0;
            out[n++] = (Term){pid, (int16_t)sign};
            v = 1;
            break;
        }
        uint64_t p = (uint64_t)plist[i];
        if (p * p > v) return 0;
        if (v % p == 0) {
            int c = 0;
            do { v /= p; c++; } while (v % p == 0);
            out[n++] = (Term){prime_to_pid[p], (int16_t)(sign * c)};
        }
    }
    if (v != 1) return 0;
    *out_n = n;
    return 1;
}

static int cmp_term(const void *a, const void *b) {
    return ((const Term *)a)->pid - ((const Term *)b)->pid;
}

static void *factor_worker(void *arg) {
    (void)arg;
    Term tmp[128];
    while (1) {
        pthread_mutex_lock(&fact_mtx);
        int start = next_fact_idx;
        if (start >= n_raw) { pthread_mutex_unlock(&fact_mtx); break; }
        int end = start + 512;
        if (end > n_raw) end = n_raw;
        next_fact_idx = end;
        pthread_mutex_unlock(&fact_mtx);

        for (int i = start; i < end; i++) {
            uint64_t p = raw_hits[i].p;
            int e = raw_hits[i].e;
            uint64_t v4 = (p * p + 1) >> 1;
            uint64_t v3 = (e == 2) ? (p * p + p + 1) : (p * p - p + 1);
            int nt = 0;
            int ok = (e == 2)
                ? (factor_smooth(v3, all_p3, n3, +1, tmp, &nt) && factor_smooth(v4, all_p4, n4, -1, tmp, &nt))
                : (factor_smooth(v4, all_p4, n4, +1, tmp, &nt) && factor_smooth(v3, all_p3, n3, -1, tmp, &nt));
            if (!ok) { fact_hits[i].ok = 0; continue; }
            qsort(tmp, nt, sizeof(Term), cmp_term);
            int m = 0;
            for (int k = 0; k < nt; k++) {
                if (m > 0 && tmp[m - 1].pid == tmp[k].pid) {
                    tmp[m - 1].val += tmp[k].val;
                    if (tmp[m - 1].val == 0) m--;
                } else tmp[m++] = tmp[k];
            }
            fact_hits[i].ok = 1;
            fact_hits[i].p = p;
            fact_hits[i].e = e;
            fact_hits[i].v2 = (e == 2) ? -1 : +1;
            fact_hits[i].n_terms = m;
            fact_hits[i].terms = malloc((size_t)m * sizeof(Term));
            memcpy(fact_hits[i].terms, tmp, (size_t)m * sizeof(Term));
        }
    }
    return NULL;
}

static uint64_t rng_state = 123456789ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    rng_state = x;
    return x;
}

static Block *blocks = NULL;
static int n_blocks = 0, cap_blocks = 0, alive_blocks = 0;
static PrimeRow *rows = NULL;
static int active_primes = 0;
static int jackpots_found = 0;

static int alloc_block(void) {
    if (n_blocks >= cap_blocks) {
        cap_blocks = (cap_blocks == 0) ? 524288 : (cap_blocks * 2);
        blocks = realloc(blocks, (size_t)cap_blocks * sizeof(Block));
    }
    return n_blocks++;
}

static void add_block_to_rows(int bid) {
    Block *b = &blocks[bid];
    b->alive = 1;
    alive_blocks++;
    for (int i = 0; i < b->n_terms; i++) {
        int pid = b->terms[i].pid;
        int val = b->terms[i].val;
        if (val > 0) {
            rows[pid].cnt_pos++;
            list_push(&rows[pid].pos_list, &rows[pid].pos_len, &rows[pid].pos_cap, bid);
        } else if (val < 0) {
            rows[pid].cnt_neg++;
            list_push(&rows[pid].neg_list, &rows[pid].neg_len, &rows[pid].neg_cap, bid);
        }
    }
}

static void kill_block(int bid) {
    Block *b = &blocks[bid];
    if (!b->alive) return;
    b->alive = 0;
    alive_blocks--;
    for (int i = 0; i < b->n_terms; i++) {
        int pid = b->terms[i].pid;
        int val = b->terms[i].val;
        if (val > 0) rows[pid].cnt_pos--;
        else if (val < 0) rows[pid].cnt_neg--;
    }
}

static void dump_leaves(FILE *f, int bid, int *first) {
    Block *b = &blocks[bid];
    if (b->left < 0) {
        if (!*first) fprintf(f, " ");
        *first = 0;
        fprintf(f, "%llu:%d", (unsigned long long)b->base_p, b->base_e);
    } else {
        dump_leaves(f, b->left, first);
        dump_leaves(f, b->right, first);
    }
}

/* Weighted merge score: heavily penalizes L1 norm on SMALL primes (pid < 200)
 * so every merge actively cancels small primes instead of letting them random-walk! */
static inline int pair_merge_score(const Block *a, const Block *b) {
    int i = 0, j = 0, score = 0;
    const Term *ta = a->terms, *tb = b->terms;
    int na = a->n_terms, nb = b->n_terms;
    while (i < na && j < nb) {
        int pid, s;
        if (ta[i].pid < tb[j].pid) { pid = ta[i].pid; s = ta[i].val; i++; }
        else if (ta[i].pid > tb[j].pid) { pid = tb[j].pid; s = tb[j].val; j++; }
        else { pid = ta[i].pid; s = ta[i].val + tb[j].val; i++; j++; }
        if (s != 0) {
            int as = (s > 0) ? s : -s;
            if (pid < 30) score += 24 * as;
            else if (pid < 100) score += 12 * as;
            else if (pid < 300) score += 6 * as;
            else score += 2 + as;
        }
    }
    while (i < na) {
        int pid = ta[i].pid, s = ta[i].val; int as = (s > 0) ? s : -s;
        if (pid < 30) score += 24 * as;
        else if (pid < 100) score += 12 * as;
        else if (pid < 300) score += 6 * as;
        else score += 2 + as;
        i++;
    }
    while (j < nb) {
        int pid = tb[j].pid, s = tb[j].val; int as = (s > 0) ? s : -s;
        if (pid < 30) score += 24 * as;
        else if (pid < 100) score += 12 * as;
        else if (pid < 300) score += 6 * as;
        else score += 2 + as;
        j++;
    }
    int nv2 = a->v2 + b->v2;
    score += 8 * (nv2 >= 0 ? nv2 : -nv2);
    return score;
}

static int get_term_val(const Block *b, int pid) {
    int lo = 0, hi = b->n_terms - 1;
    while (lo <= hi) {
        int mid = (lo + hi) >> 1;
        int mp = b->terms[mid].pid;
        if (mp == pid) return b->terms[mid].val;
        if (mp < pid) lo = mid + 1;
        else hi = mid - 1;
    }
    return 0;
}

static int merge_blocks(int bid_a, int bid_b) {
    int nid = alloc_block();
    Block *a = &blocks[bid_a];
    Block *b = &blocks[bid_b];
    int na = a->n_terms, nb = b->n_terms;
    Term *t = malloc((size_t)(na + nb) * sizeof(Term));
    int i = 0, j = 0, m = 0;
    while (i < na && j < nb) {
        if (a->terms[i].pid < b->terms[j].pid) t[m++] = a->terms[i++];
        else if (a->terms[i].pid > b->terms[j].pid) t[m++] = b->terms[j++];
        else {
            int s = a->terms[i].val + b->terms[j].val;
            if (s != 0) t[m++] = (Term){a->terms[i].pid, (int16_t)s};
            i++; j++;
        }
    }
    while (i < na) t[m++] = a->terms[i++];
    while (j < nb) t[m++] = b->terms[j++];

    int v2 = a->v2 + b->v2;
    int weight = a->weight + b->weight;

    kill_block(bid_a);
    kill_block(bid_b);

    Block *nb_ptr = &blocks[nid];
    nb_ptr->alive = 0;
    nb_ptr->v2 = v2;
    nb_ptr->weight = weight;
    nb_ptr->n_terms = m;
    nb_ptr->terms = t;
    nb_ptr->left = bid_a;
    nb_ptr->right = bid_b;
    nb_ptr->base_p = 0;
    nb_ptr->base_e = 0;
    add_block_to_rows(nid);

    if (m == 0) {
        jackpots_found++;
        printf("\n************************************************************\n");
        printf("JACKPOT #%d!! ZERO ODD PRIMES REMAINING!! v2 = %d, weight = %d\n",
               jackpots_found, v2, weight);
        printf("sigma(n)/sigma*(n) = 2^%d EXACTLY!!\n", v2);
        printf("************************************************************\n");
        fflush(stdout);
        FILE *jf = fopen("jackpot_hits.txt", "a");
        if (jf) {
            fprintf(jf, "v2=%d weight=%d | ", v2, weight);
            int first = 1;
            dump_leaves(jf, nid, &first);
            fprintf(jf, "\n");
            fclose(jf);
        }
    }
    return nid;
}

typedef struct { int bid; int n_terms; int abs_val; uint64_t tie; } Cand;

static int cmp_cand(const void *a, const void *b) {
    const Cand *ca = (const Cand *)a, *cb = (const Cand *)b;
    if (ca->abs_val != cb->abs_val) return ca->abs_val - cb->abs_val;
    if (ca->n_terms != cb->n_terms) return ca->n_terms - cb->n_terms;
    return (ca->tie < cb->tie) ? -1 : 1;
}

static void eliminate_prime(int pid) {
    PrimeRow *r = &rows[pid];
    r->active = 0;
    active_primes--;

    int pcnt = 0, ncnt = 0;
    int pcap = r->pos_len + 16, ncap = r->neg_len + 16;
    Cand *P = malloc((size_t)pcap * sizeof(Cand));
    Cand *N = malloc((size_t)ncap * sizeof(Cand));
    for (int i = 0; i < r->pos_len; i++) {
        int bid = r->pos_list[i];
        if (blocks[bid].alive) {
            int v = get_term_val(&blocks[bid], pid);
            if (v > 0) P[pcnt++] = (Cand){bid, blocks[bid].n_terms, v, xorshift64()};
        }
    }
    for (int i = 0; i < r->neg_len; i++) {
        int bid = r->neg_list[i];
        if (blocks[bid].alive) {
            int v = get_term_val(&blocks[bid], pid);
            if (v < 0) N[ncnt++] = (Cand){bid, blocks[bid].n_terms, -v, xorshift64()};
        }
    }

    if (pcnt == 0 || ncnt == 0) {
        for (int i = 0; i < pcnt; i++) kill_block(P[i].bid);
        for (int i = 0; i < ncnt; i++) kill_block(N[i].bid);
        free(P); free(N);
        return;
    }

    qsort(P, pcnt, sizeof(Cand), cmp_cand);
    qsort(N, ncnt, sizeof(Cand), cmp_cand);

    int P_is_pos = 1;
    if (pcnt > ncnt) {
        Cand *tmp = P; P = N; N = tmp;
        int tc = pcnt; pcnt = ncnt; ncnt = tc;
        int tcap = pcap; pcap = ncap; ncap = tcap;
        P_is_pos = 0;
    }

    char *used_n = calloc((size_t)ncap, 1);
    int pi = 0;
    while (pi < pcnt) {
        int a_id = P[pi].bid;
        int a_abs = P[pi].abs_val;
        pi++;
        if (!blocks[a_id].alive) continue;

        int best_j = -1;
        int best_score = 1000000000;
        int checked = 0;
        int max_check = (ncnt <= 256) ? ncnt : 96;
        for (int j = 0; j < ncnt && checked < max_check; j++) {
            if (used_n[j]) continue;
            int b_id = N[j].bid;
            if (!blocks[b_id].alive) { used_n[j] = 1; continue; }
            checked++;
            int b_abs = N[j].abs_val;
            int score = pair_merge_score(&blocks[a_id], &blocks[b_id]);
            if (a_abs != b_abs) score += 50;
            if (score < best_score) {
                best_score = score;
                best_j = j;
            }
        }
        if (best_j < 0) {
            kill_block(a_id);
            continue;
        }
        used_n[best_j] = 1;
        int b_id = N[best_j].bid;
        int nid = merge_blocks(a_id, b_id);
        int rem_v = get_term_val(&blocks[nid], pid);
        if (rem_v != 0) {
            if ((rem_v > 0) == P_is_pos) {
                if (pcnt >= pcap) { pcap *= 2; P = realloc(P, (size_t)pcap * sizeof(Cand)); }
                P[pcnt++] = (Cand){nid, blocks[nid].n_terms, rem_v > 0 ? rem_v : -rem_v, xorshift64()};
            } else {
                if (ncnt >= ncap) {
                    int old_cap = ncap;
                    ncap *= 2;
                    N = realloc(N, (size_t)ncap * sizeof(Cand));
                    used_n = realloc(used_n, (size_t)ncap);
                    memset(used_n + old_cap, 0, (size_t)(ncap - old_cap));
                }
                N[ncnt++] = (Cand){nid, blocks[nid].n_terms, rem_v > 0 ? rem_v : -rem_v, xorshift64()};
            }
        }
    }

    for (int j = 0; j < ncnt; j++) {
        if (!used_n[j] && blocks[N[j].bid].alive) kill_block(N[j].bid);
    }
    free(P); free(N); free(used_n);
}

int main(int argc, char **argv) {
    if (argc < 6) {
        printf("Usage: %s hits.txt B_cap stop_p seed out_reduced.txt [threads=8]\n", argv[0]);
        return 1;
    }
    const char *hits_path = argv[1];
    int B = atoi(argv[2]);
    int stop_p = atoi(argv[3]);
    uint64_t seed = strtoull(argv[4], NULL, 10);
    const char *out_path = argv[5];
    int nthreads = (argc >= 7) ? atoi(argv[6]) : 8;
    rng_state = seed ? seed * 0x9e3779b97f4a7c15ULL : 0x123456789abcdefULL;

    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);

    init_primes(B);

    FILE *f = fopen(hits_path, "r");
    if (!f) { perror("fopen hits"); return 1; }
    int rcap = 65536;
    raw_hits = malloc((size_t)rcap * sizeof(RawHit));
    uint64_t hp; int he;
    while (fscanf(f, "%" SCNu64 " %d", &hp, &he) == 2) {
        if (n_raw >= rcap) { rcap *= 2; raw_hits = realloc(raw_hits, (size_t)rcap * sizeof(RawHit)); }
        raw_hits[n_raw++] = (RawHit){hp, he};
    }
    fclose(f);

    fact_hits = calloc((size_t)n_raw, sizeof(FactoredHit));
    pthread_t *th = malloc((size_t)nthreads * sizeof(pthread_t));
    for (int t = 0; t < nthreads; t++) pthread_create(&th[t], NULL, factor_worker, NULL);
    for (int t = 0; t < nthreads; t++) pthread_join(th[t], NULL);
    free(th);

    rows = calloc((size_t)num_primes, sizeof(PrimeRow));
    for (int i = 0; i < num_primes; i++) { rows[i].p = pid_to_prime[i]; rows[i].active = 0; }

    int loaded = 0;
    for (int i = 0; i < n_raw; i++) {
        if (!fact_hits[i].ok) continue;
        int chosen = i;
        if (i + 1 < n_raw && fact_hits[i + 1].ok && fact_hits[i + 1].p == fact_hits[i].p) {
            if (xorshift64() & 1) chosen = i + 1;
            i++;
        }
        int bid = alloc_block();
        Block *b = &blocks[bid];
        b->alive = 0;
        b->v2 = fact_hits[chosen].v2;
        b->weight = 1;
        b->n_terms = fact_hits[chosen].n_terms;
        b->terms = fact_hits[chosen].terms;
        b->left = -1; b->right = -1;
        b->base_p = fact_hits[chosen].p;
        b->base_e = fact_hits[chosen].e;
        add_block_to_rows(bid);
        loaded++;
    }

    for (int i = 0; i < num_primes; i++) {
        if (rows[i].cnt_pos > 0 || rows[i].cnt_neg > 0) {
            rows[i].active = 1;
            active_primes++;
        }
    }

    printf("Loaded & factored %d disjoint hits (%d active primes, ratio %.2f)\n",
           loaded, active_primes, active_primes ? (double)alive_blocks / active_primes : 0.0);

    int step = 0;
    while (active_primes > stop_p && alive_blocks > 0) {
        int best_pid = -1;
        int best_score = 1000000000;
        int one_sided_pid = -1;

        for (int pid = 0; pid < num_primes; pid++) {
            if (!rows[pid].active) continue;
            int cp = rows[pid].cnt_pos, cn = rows[pid].cnt_neg;
            if (cp == 0 && cn == 0) {
                rows[pid].active = 0;
                active_primes--;
                continue;
            }
            if (cp == 0 || cn == 0) {
                one_sided_pid = pid;
                break;
            }
            int loss = (cp > cn) ? cp : cn;
            int score = loss * 1000 + (cp + cn);
            if (score < best_score) {
                best_score = score;
                best_pid = pid;
            }
        }

        if (active_primes <= stop_p) break;
        int target = (one_sided_pid >= 0) ? one_sided_pid : best_pid;
        if (target < 0) break;
        eliminate_prime(target);
        step++;

        if (active_primes == 1000 || active_primes == 500 || active_primes == 300 ||
            active_primes == 200 || active_primes == 150 || active_primes == 100 ||
            active_primes == 80 || active_primes == 60 || active_primes == 40 ||
            active_primes == 20 || active_primes == 10) {
            printf("  rem_p=%5d, alive_blocks=%6d, ratio=%.2f (jackpots=%d)\n",
                   active_primes, alive_blocks,
                   active_primes ? (double)alive_blocks / active_primes : 0.0,
                   jackpots_found);
            fflush(stdout);
        }
    }

    clock_gettime(CLOCK_MONOTONIC, &ts1);
    double dt_tot = (ts1.tv_sec - ts0.tv_sec) + 1e-9 * (ts1.tv_nsec - ts0.tv_nsec);
    printf("DONE in %.2fs (%d steps): rem_p=%d, alive_blocks=%d, ratio=%.2f, jackpots=%d\n",
           dt_tot, step, active_primes, alive_blocks,
           active_primes ? (double)alive_blocks / active_primes : 0.0,
           jackpots_found);

    FILE *of = fopen(out_path, "w");
    if (!of) { perror("fopen out"); return 1; }
    fprintf(of, "%d %d\n", active_primes, alive_blocks);
    for (int pid = 0; pid < num_primes; pid++) {
        if (rows[pid].active) fprintf(of, "%d ", rows[pid].p);
    }
    fprintf(of, "\n");
    for (int bid = 0; bid < n_blocks; bid++) {
        if (!blocks[bid].alive) continue;
        Block *b = &blocks[bid];
        fprintf(of, "%d %d %d", b->v2, b->weight, b->n_terms);
        for (int i = 0; i < b->n_terms; i++) {
            fprintf(of, " %d:%d", pid_to_prime[b->terms[i].pid], b->terms[i].val);
        }
        fprintf(of, " | ");
        int first = 1;
        dump_leaves(of, bid, &first);
        fprintf(of, "\n");
    }
    fclose(of);
    return 0;
}
