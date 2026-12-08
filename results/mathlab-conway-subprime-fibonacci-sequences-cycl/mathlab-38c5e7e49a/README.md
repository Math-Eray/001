# conway-subprime-fibonacci-sequences-cycl

**Original conjecture.** Define s(1)=1, s(m)=m if m is prime, and s(m)=m/lpf(m) if m is composite, where lpf(m) is the least prime factor of m. A subprime Fibonacci sequence is x_0, x_1, ... with x_k = s(x_{k-1} + x_{k-2}) fo

**Current status.** PARTIAL — partial results; full conjecture open (DRAFT/PARTIAL: not a proof of the full conjecture).

## Results

| Result | Evidence |
|---|---|

## Open problems

- If (x_k, x_{k+1}) = (x_j, x_{j+1}) for j: If (x_k, x_{k+1}) = (x_j, x_{j+1}) for j < k then the sequence is eventually periodic from j.
- s(m) <= m for all m, with equality only : s(m) <= m for all m, with equality only for m = 1 or m prime.
- For a bounded starting range, the set of: For a bounded starting range, the set of attainable consecutive pairs is finite, so either a pair repeats or the sequence leaves the bound; record which occurs.
- Main statement: Define s(1)=1, s(m)=m if m is prime, and s(m)=m/lpf(m) if m is composite, where lpf(m) is the least prime factor of m. A subprime Fibonacci sequence is x_0, x_1
- pair-dynamics: Proved at the mathematical planning level. Positivity follows because \(s(m)\) is positive on positive inputs. If \(P_i=P_j\) with \(i<j\), determinism gives \(
- exact-transition: Unproved. Implement and verify the exact transition, including the value at 1 and the agreement between the least-prime-factor calculation and the mathematical 
- certificate-spec: Certificate criterion proved at the mathematical planning level. Give each certified state a unique record. At rank zero, verify that its transition is the next
- finite-verification: Unproved. Explore the allowed starts with exact transitions, detecting repeated pair states on the active path and reusing already classified states. Generate a

## Files

- [Proof](PROOF.md)
- [Limitations](LIMITATIONS.md)

## Reproduce

```sh
# no formal proof in this package
```

## Authors and contributions

Prepared with MathLab Studio for the repository owner; see AI_USAGE_DISCLOSURE.md. Cite other researchers' work as listed in References.

## References

- Conway’s subprime Fibonacci sequences (arXiv:1207.5099)
- Conway’s subprime Fibonacci sequences (arXiv:1207.5099)
- Conway's Subprime Fibonacci Sequences (doi:10.4169/math.mag.87.5.323)
- Non-Existence of Non-Trivial 2-Run Cycles in Subprime Fibonacci Sequences up to Length 80, with Non-Degeneracy of the Bilinear Casework (doi:10.5281/zenodo.22330524)
- A tame cycle of period 15 in a subprime Tribonacci sequence (doi:10.5281/zenodo.23640622)
- A Note on Prime Fibonacci Sequences (doi:10.1080/00150517.2016.12427839)
- Conway's potential function via the Gassner representation (arXiv:1709.03479)
- A new combinatorial interpretation of the Fibonacci numbers squared (arXiv:1907.06517)

_Last meaningful update: 2026-12-05_
