# A063880 — Continue the overall conjecture

**Original conjecture.** $\sigma(n) = 2\cdot\mathrm{usigma}(n) \implies n \equiv 108 \pmod{216}$

**Current status.** PARTIAL — partial results; full conjecture open (DRAFT/PARTIAL: not a proof of the full conjecture).

## Results

| Result | Evidence |
|---|---|

## Open problems

- A063880 1: Reduction: Conjecture $\iff$ unique core is $108$ $\iff$ `4 ∣ n` and `27 ∣ n` (`mod_216_iff_exponentPinning`, etc.)
- A063880 2: 2-adic / 3-adic identities, local congruences, squarefree numbers are not in the sequence
- A063880 3: **The only core with at most 3 primes is 108** (`eq_108_of_card_primeFactors_le_three`)
- A063880 4: Even three-prime cores $2^a q^b s^c$ do not exist for **any** $a$ (`not_core_even_three_prime`)
- A063880 5: Non-vanishing tools: parity T1, sign T2/T3 ([A063880Structure.lean](MathProof/A063880Structure.lean))
- A063880 6: Radical bound: $\mathrm{core} < (2\cdot\mathrm{rad})^{2^{2k-1}}$
- A063880 7: Even-core structure theorem (all $k$): bounded primes $\implies$ bounded exponents; for $k = 3$ primes are bounded too (explicit constants $N_0(k) = \lceil 36 k
- A063880 8: Absorption theorem for $ | F | = 1$ solutions at infinity: $(1+p^e)/(p+1)$ is squarefree, all its prime factors lie in $S$, and $\tau(e) \le v_2(e+1) - 1$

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

- Combined Reduced-Rank Transform (doi:10.3842/SIGMA.2006.039)
- Q-Curvature, Spectral Invariants, and Representation Theory (doi:10.3842/SIGMA.2007.090)
- The Fibonacci Sequence via the sigma transform (arXiv:1401.0243)
- Effect of sigma(600)-Production in pp_bar to 3pi0 at rest (doi:10.1016/S0375-9474(00)00253-0)
- Summary talk at the conference on the sigma resonance (arXiv:hep-ph/0008135)
- Parametrized stochastic multi-armed bandits with binary rewards (doi:10.1109/acc.2011.5991289)
- Finite mixture regression models and applications (doi:10.7282/t3s75fd9)
- rjd3highfreq: Seasonal Adjustment of High Frequency Data with 'JDemetra+ 3.x' (doi:10.32614/cran.package.rjd3highfreq)

_Last meaningful update: 2026-12-04_
