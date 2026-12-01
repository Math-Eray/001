#!/usr/bin/env python3
"""
Verification and variant exploration for OEIS A370630:
  Lexicographically earliest sequence of distinct positive integers such that
  the Zeckendorf expansions of two consecutive terms have exactly one common term.

Checks:
  1. Strict order-preservation of Zeckendorf bitmasks (Fibbinary A003714) and max-bit characterization.
  2. Exact agreement with the 67 terms published on OEIS A370630.
  3. Structural invariants used in the proof (K_{n+1} <= K_n + 2, tainting count |U| <= M - 1).
  4. Arbitrary starting terms a(1) = x0.
  5. Generalizations covered by the Abstract Theorem:
     - Tribonacci (forbidden 111, d = 3, g = 2)
     - 3-sparse Zeckendorf / Narayana (gap >= 3, d = 2, g = 3)
  6. Boundary cases outside the theorem:
     - Base-2 analogue A226077 (no forbidden 1-run, d = inf)
     - r = 2 common Zeckendorf terms
"""

from __future__ import annotations

OEIS_A370630_67 = [
    1, 4, 3, 11, 8, 9, 6, 5, 7, 2, 10, 12, 14, 13, 15, 16, 18, 17, 20, 23,
    21, 22, 19, 25, 26, 24, 27, 29, 28, 30, 35, 33, 37, 32, 38, 34, 36, 31,
    41, 42, 39, 43, 47, 40, 44, 48, 45, 49, 46, 52, 60, 53, 56, 51, 58, 50,
    59, 55, 57, 54, 61, 63, 62, 64, 68, 65, 69,
]

OEIS_A226077_20 = [
    1, 3, 2, 6, 4, 5, 9, 7, 10, 8, 11, 12, 20, 13, 17, 15, 18, 14, 19, 16,
]


def build_fibs(limit: int) -> list[int]:
    fib = [0, 1]
    while fib[-1] <= limit:
        fib.append(fib[-1] + fib[-2])
    return fib


def build_zeck_masks(M: int) -> tuple[list[int], list[int]]:
    """Return (fib, z) where z[m] is the bitmask of Z(m) for 1 <= m <= M."""
    fib = build_fibs(M + 10)
    z = [0] * (M + 1)
    k = 2  # fib[2] = 1
    for m in range(1, M + 1):
        while fib[k + 1] <= m:
            k += 1
        z[m] = (1 << (k - 2)) | z[m - fib[k]]
    return fib, z


def run_greedy_masks(masks: list[int], N: int, start: int = 1, common: int = 1) -> tuple[list[int], int]:
    """
    Greedy sequence on indices 1..len(masks)-1 with popcount(masks[a(n)] & masks[a(n+1)]) == common.
    Returns (seq[1..N] as 0-indexed list of length N, min_unused).
    """
    M = len(masks) - 1
    used = bytearray(M + 1)
    seq = [start]
    used[start] = 1
    min_u = 1
    while min_u <= M and (used[min_u] or masks[min_u].bit_count() < common):
        min_u += 1

    for _ in range(1, N):
        pz = masks[seq[-1]]
        x = min_u
        while x <= M:
            if not used[x]:
                c = pz & masks[x]
                if common == 1:
                    ok = bool(c) and (c & (c - 1)) == 0
                else:
                    ok = c.bit_count() == common
                if ok:
                    seq.append(x)
                    used[x] = 1
                    while min_u <= M and (used[min_u] or masks[min_u].bit_count() < common):
                        min_u += 1
                    break
            x += 1
        else:
            raise RuntimeError(f"Buffer M={M} exhausted at step {len(seq)}")
    return seq, min_u


def verify_order_and_fib_bounds(M: int = 5000) -> None:
    fib, z = build_zeck_masks(M)
    for m in range(1, M):
        assert z[m] < z[m + 1], f"Order violated at {m}"
        assert (z[m] & (z[m] << 1)) == 0, f"Adjacent 1-bits at {m}"
        h = z[m].bit_length() - 1
        assert fib[h + 2] <= m < fib[h + 3], f"Max-bit bound failed at {m}"
    print(f"[OK] Order-preservation & F_{{H+2}} <= m < F_{{H+3}} verified for 1 <= m <= {M}")


def verify_a370630_and_invariants(N: int = 5000) -> None:
    M = 8000
    fib, z = build_zeck_masks(M)
    seq, min_u = run_greedy_masks(z, N, start=1, common=1)
    assert seq[: len(OEIS_A370630_67)] == OEIS_A370630_67, "Mismatch with OEIS A370630!"
    print(f"[OK] Exact match with OEIS A370630 first {len(OEIS_A370630_67)} terms")

    # Check K_{n+1} <= K_n + 2 invariant
    K = z[seq[0]].bit_length() - 1
    max_jump = 0
    for val in seq[1:]:
        hz = z[val].bit_length() - 1
        if hz > K:
            max_jump = max(max_jump, hz - K)
            K = hz
    assert max_jump <= 2, f"K jump exceeded 2: {max_jump}"
    print(f"[OK] Jump bound K_{{n+1}} <= K_n + 2 verified on N={N} (observed max jump = {max_jump})")

    # Check tainting count |U| <= M - 1 for all M in 1..100 before M's first appearance
    inv = {v: i + 1 for i, v in enumerate(seq)}
    max_taint_ratio = 0.0
    for target in range(1, 101):
        pos = inv[target]
        S = z[target]
        s_max = S.bit_length() - 1
        tainted = set()
        for idx in range(pos - 1):  # terms before target appears
            zv = z[seq[idx]]
            if zv.bit_count() == 2:
                hi = zv.bit_length() - 1
                lo = (zv & -zv).bit_length() - 1
                if hi >= s_max + 2 and ((S >> lo) & 1):
                    tainted.add(hi)
        assert len(tainted) <= target - 1, f"Tainting bound failed for M={target}"
        if target > 1:
            max_taint_ratio = max(max_taint_ratio, len(tainted) / (target - 1))
    print(f"[OK] Tainting bound |U| <= M - 1 verified for M=1..100 (max |U|/(M-1) = {max_taint_ratio:.3f})")
    print(f"     A370630 at N={N}: min_unused={min_u}, max_seen={max(seq)}")


def verify_arbitrary_starts() -> None:
    _, z = build_zeck_masks(10000)
    print("\n[Arbitrary starting terms a(1) = x0 (N=3000)]:")
    for x0 in [2, 3, 5, 10, 50, 100]:
        seq, min_u = run_greedy_masks(z, 3000, start=x0, common=1)
        print(f"  x0={x0:3d}: first 10={seq[:10]}, min_unused={min_u}, max_seen={max(seq)}")


def verify_variants() -> None:
    print("\n[Variants comparison (N=3000)]:")

    # 1. Tribonacci (no 111, d=3, g=2)
    trib = [0]
    x = 1
    while len(trib) <= 10000:
        if (x & (x << 1) & (x << 2)) == 0:
            trib.append(x)
        x += 1
    seq_t, mu_t = run_greedy_masks(trib, 3000, start=1, common=1)
    print(f"  Tribonacci (d=3, g=2)     : first 12={seq_t[:12]}, min_u={mu_t}, max={max(seq_t)}")

    # 2. 3-sparse Zeckendorf / Narayana (gap >= 3, d=2, g=3)
    nar = [0]
    x = 1
    while len(nar) <= 10000:
        if (x & (x << 1)) == 0 and (x & (x << 2)) == 0:
            nar.append(x)
        x += 1
    seq_n, mu_n = run_greedy_masks(nar, 3000, start=1, common=1)
    print(f"  3-sparse Zeck (d=2, g=3)  : first 12={seq_n[:12]}, min_u={mu_n}, max={max(seq_n)}")

    # 3. Base-2 analogue A226077 (d=inf, outside theorem)
    bin_masks = list(range(12000))
    seq_b, mu_b = run_greedy_masks(bin_masks, 3000, start=1, common=1)
    assert seq_b[: len(OEIS_A226077_20)] == OEIS_A226077_20, "Mismatch with OEIS A226077!"
    print(f"  Base-2 A226077 (d=inf)    : first 12={seq_b[:12]}, min_u={mu_b}, max={max(seq_b)} [matches OEIS A226077]")

    # 4. r=2 Zeckendorf (common=2, outside theorem)
    _, z = build_zeck_masks(10000)
    seq_r2, mu_r2 = run_greedy_masks(z, 3000, start=4, common=2)
    print(f"  Zeckendorf r=2 (common=2) : first 12={seq_r2[:12]}, min_u_valid={mu_r2}, max={max(seq_r2)}")


if __name__ == "__main__":
    verify_order_and_fib_bounds()
    verify_a370630_and_invariants()
    verify_arbitrary_starts()
    verify_variants()
