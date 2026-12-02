# Erdős–Straus Conjecture ($4/n = 1/x + 1/y + 1/z$): Literature Review & Critical Audit (2026-12-01)

Goal of this project: discover and rigorously prove (with Lean 4 formalization) a genuinely new,
publishable elementary infinite parametric family solving
$$
\frac{4}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z} \qquad (x, y, z \in \mathbb{Z}_{>0})
$$
that covers an infinite set of primes $p \equiv 1 \pmod{24}$ (specifically penetrating Mordell's six
hard residue classes modulo $840$ and/or escaping known fixed-shift and modulator-$1$ families).

---

## 1. Critical Audit of the 2025–2026 Preprints

None of the four 2025–2026 Erdős–Straus preprints below has yet undergone peer review. Reading
them directly reveals major structural overlaps, one outright gap, and precise obstructions that
shape what counts as a genuinely new result.

### 1.1 Mballa (2026-02 / v2 2026-03, arXiv:2602.20036)
*Title:* *A unified parametric approach to the Erdős–Straus conjecture with explicit solutions for a set of integers of natural density one.*

- **Construction:** Introduces $F_{x,t}^{(k)}(n) = t^2(kx-n)^2 - 2nxt$, asserting that $k/n = 1/x+1/y+1/z$ is equivalent to $F_{x,t}^{(k)}(n) = m^2$ for some $x, t \in \mathbb{N}^*$, with $y, z = t(kx-n) \pm m$. For $k=4$ and $n \equiv 1 \pmod 4$, Proposition 4 takes a divisor $b \mid n$ with $b \equiv 3 \pmod 4$, sets $x = (n+b)/4$, $t = n(n+b)/(2b^2) \in \mathbb{N}^*$, yielding $F = 0$ and the symmetric solution $y = z = tb$.
- **Audit findings (two critical limitations):**
  1. **The claimed equivalence fails in the forward direction for $t \in \mathbb{N}^*$.** From $nx(y+z) = yz(4x-n)$, writing $y+z = 2t(4x-n)$ does *not* force $t \in \mathbb{N}^*$: e.g., $4/5 = 1/2 + 1/5 + 1/10$ has $x=2, 4x-n=3, y+z=15$, giving $t = 5/2 \notin \mathbb{N}^*$; $4/73 = 1/20 + 1/219 + 1/4380$ has $4x-n=7, y+z=4599$, giving $t = 657/2 \notin \mathbb{N}^*$. Thus $F = m^2$ with $t \in \mathbb{N}^*$ is sufficient, not necessary.
  2. **Covers zero primes $p \equiv 1 \pmod 4$.** Proposition 4 requires a divisor $b \mid n$ with $b \equiv 3 \pmod 4$. A prime $p \equiv 1 \pmod 4$ has only divisors $1$ and $p$, both $\equiv 1 \pmod 4$. The density-one theorem is merely Landau's 1908 result that almost all integers have a prime factor $q \equiv 3 \pmod 4$ (whose Erdős–Straus solvability follows immediately by scaling $4/q$).
- **Takeaway:** Any family we construct must provably contain infinitely many *primes* $p \equiv 1 \pmod{24}$ (not merely composite $n \equiv 1 \pmod 4$).

### 1.2 Ghermoul (2025-08, arXiv:2508.07383)
*Title:* *Exact Polynomial Families Solving the Erdős–Straus Equation.*

- **Construction:** Defines four polynomials $p_1, p_2, p_3, p_4$ in $x, y, z \ge 1$ for $a = 4p_i + 1$:
  - $4p_1 + 1 = (4x-1)(4yz-1)$ (always composite);
  - $4p_2 + 1 = (4x-1)(4yz-1) - 4xz = 4z(4xy-x-y) - (4x-1)$;
  - $4p_3 + 1 = (4x-3)(8y-3)$ (composite for $x > 1$; for $x = 1$ gives $8y-3 \equiv 5 \pmod 8$);
  - $4p_4 + 1 = (2x-1)^2$ (squares; handled by reduction to $2x-1$).
  Conjectures that $\{p_1, p_2, p_3, p_4\}$ cover all $q \ge 1$ (checked to $q = 10^9$), and that $4p_2+1$ covers all primes $p \equiv 1 \pmod 4$ (checked to $1.2 \times 10^{10}$).
- **Audit findings:**
  1. **Identity with known Type I $u=1$ slice and Bello-Hernández's cubic surface.** Setting $u = 1$, $f = 4x-1$, $e = 4y-1$, $d = 4xy-x-y$ (so $4d+1 = ef$) and $c = z$ in the standard Elsholtz–Tao Type I criterion ($f \mid 4u^2 d + 1$, $4ud \mid n+f$) yields $n = 4z(4xy-x-y) - (4x-1) = 4p_2(x,y,z)+1$. Moreover, with $(\alpha+1, 4\beta+3, 4\gamma+3) = (z, 4x-1, 4y-1)$, this is **identical** to Bello-Hernández, Benito, and Fernández's 2012/2026 cubic surface polynomial $P(\alpha+1, 4\beta+3, 4\gamma+3) = (\alpha+1)(4\beta+3)(4\gamma+3) - (\alpha+1) - (4\beta+3)$.
  2. **No proof of prime coverage.** The surjectivity onto primes $p \equiv 1 \pmod{24}$ is purely conjectural; fixing $x, y$ reduces to linear congruences already classified by Salez (2014).

### 1.3 Bello-Hernández, Benito, and Fernández (2026-06, arXiv:2606.10922)
*Title:* *A Divisor Parametrization for the Erdős–Straus Conjecture.*

- **Construction:** Defines $\mathrm{fab}(n, a, b)$ as the least divisor $k \mid a+bn$ with $k \equiv 3 \pmod 4$, $4b \mid \frac{a+bn}{k}(n+k)$, and $4a \mid n\frac{a+bn}{k}(n+k)$. Proves completeness (Theorem 5): admissible triples $(a,b,k)$ recover all decompositions of $4/n$ for $n \equiv 1 \pmod 4$. Proves translation invariance ($n \mapsto n + 4abk$ preserves admissibility) and recalls their 2012 theorem (Theorem 8) that fixing 3 of 4 parameters in Type I/II yields finitely many congruence classes and cannot cover all primes $p \equiv 1 \pmod 4$.
- **Computational claim:** All primes $p \equiv 1 \pmod 4$ with $p < 10^{14}$ are detected by $\mathrm{fab}(p, a, b)$ with $1 \le a, b \le 11$ (though 7 nonsquare composites below $10^{14}$ fail this window). Also notes that Ventas's FCT (arXiv:2605.04551) sits inside the $b=1$ layer, and their polynomial $P(\alpha+1, 4\beta+3, 4\gamma+3)$ contains no perfect squares.
- **Takeaway:** Useful as a unified language and benchmark; confirms that bounded-parameter searches give strong empirical coverage but no proof.

### 1.4 Dahan (2026-08 / v2 2026-11, arXiv:2608.24035)
*Title:* *Sieve dimension and search depth for the Erdős–Straus conjecture, $n \equiv 1 \pmod{24}$.*

- **Construction & main theorems (most rigorous of the 2025–2026 preprints):**
  - At fixed shift $c = 4x - n \equiv 3 \pmod 4$ ($0 < c \le 2n$) and $K = (n+c)/4$, $4/n$ has a solution with first denominator $K$ iff there exist coprime $d_1, d_2 \mid K$ with $d_1+d_2 \equiv 0 \pmod c$ (untwisted / Type II) or $nd_1+d_2 \equiv 0 \pmod c$ (twisted / Type I).
  - Normal form of Type II (Theorem 3.9): $4/n$ has a Type II solution iff some $an+u$ ($\gcd(a,u)=1$) has a divisor $s \equiv -1 \pmod{4ua}$.
  - Shows the "hyperbolic" family $n = 4\alpha uv - u - v$ is exactly the $a=1$ slice of Type II; proves its blind spot $H(5\times 10^9)$ consists of exactly 14 primes (the 9 below $7.2 \times 10^5$ being Xu's "wild primes", arXiv:2605.23601 / 2609.29250):
    $$409, 577, 5569, 9601, 23929, 83449, 102001, 329617, 712321, 1134241, 1724209, 1726201, 5212561, 8813281.$$
  - Exact sieve dimension at fixed depth $J$: $|E_2(N; J)| \ll_J N/(\log N)^{1+A(J)/2}$ via the fixed-point-free involution $x \mapsto -x^{-1} \pmod{4m}$.
  - **Unconditional obstruction at $c = 7$ (Theorem 4.14):** Both untwisted and twisted branches fail at shift $c = 7$ for $\asymp N/(\log N)^{3/2}$ primes $n \equiv 1 \pmod{24}$ (constructed by taking $K_7 = (n+7)/4$ to be $4$ times a number primitively represented by the principal form of discriminant $-7$, forcing $(n/7) = +1$). Thus no fixed shift $c$ can leave a finite residual set.
  - Improves explicit Vaughan-type large-sieve constant to $O(N \exp(-0.0942(\log N)^{2/3}))$ (and $0.1093 - \varepsilon$).
  - Section 5 shows recent constructive preprints (affine lattices, Xu's tame/wild families, cubic surface models, Type A/B/C) are all projections of the $K = (n+c)/4$ space.

### 1.5 Pomerance–Weingartner (2025-11 / v2 2026-01, arXiv:2511.16817)
*Title:* *Exceptions to the Erdős–Straus–Schinzel conjecture.*

- Gives clean self-contained proofs of the Elsholtz–Tao Type I & Type II characterizations for $m/p$ (Corollaries 2.2 & 2.4):
  - **Type I:** $\exists a, d, f \in \mathbb{N}$ with $f \mid m a^2 d + 1$ and $mad \mid p + f$.
  - **Type II:** $\exists a, b, e \in \mathbb{N}$ with $e \mid a + b$ and $mab \mid p + e$.
- Proves Schinzel's threshold $n_m$ (if it exists) satisfies $n_m \ge \exp(m^{1/3 - \varepsilon})$, and explicitly for $m \ge 6.52 \times 10^9$ there exists a prime $p \in (m^2, 2m^2)$ with $m/p$ not a sum of 3 unit fractions.
- **Takeaway:** Stay strictly with $m = 4$; do not attempt to generalize to arbitrary $m$.

---

## 2. Classical & Other Recent Benchmarks

- **Mordell (1969) / Rosati (1954) / Yamamoto (1965):** Elementary polynomial identities cover all $n$ except possibly primes in the 6 quadratic-residue classes modulo $840$:
  $$p \equiv 1, 121, 169, 289, 361, 529 \pmod{840} \quad (\text{i.e., } r^2 \bmod 840,\ r \in \{1, 11, 13, 17, 19, 23\}).$$
- **Schinzel (2000):** For $\gcd(a,b)=1$, $4/(at+b) = 1/F_1(t)+1/F_2(t)+1/F_3(t)$ has no solution in $\mathbb{Z}[t]^+$ if $b$ is a quadratic residue modulo $a$ (proof via Jacobi symbol $\left(\frac{-4B^2D}{4BCD-1}\right) = -1$ at square values of $at+b$).
- **Generalized Square Obstruction (folklore / remark):** By the same Jacobi-symbol proof over the UFD $\mathbb{Z}[x_1,\dots,x_k]$, *no irreducible polynomial $P(x_1,\dots,x_k)$ that takes infinitely many perfect square values on its positive domain can admit a polynomial identity $4/P = 1/F_1 + 1/F_2 + 1/F_3$ in $\mathbb{Z}[x_1,\dots,x_k]$*. In particular, homogeneous binary quadratic forms $x^2 + Dy^2$ cannot admit a single polynomial identity (Pythagorean triples give squares).
- **Salez (2014, arXiv:1406.6307):** Completely classifies all degree-1 polynomial identities $4/(at+b)$ into **7 exact modular equations** (14a–14c for Type II, 15a–15d for Type I). Notably, while $S_5$ and $S_7$ cover all quadratic non-residues mod $5$ and $7$, $S_{11} = \{0, 7, 8, 10\}$ misses the non-residues $2, 6 \pmod{11}$; $S_{13}$ misses $2, 7 \pmod{13}$; $S_{17}$ misses $3, 5, 6, 7 \pmod{17}$.
- **Elsholtz–Tao (2013, arXiv:1107.1010):** Classifies Type I/II solutions and bounds average solution counts polylogarithmically.
- **Xu (2026-05, arXiv:2605.23601; 2026-09, arXiv:2609.29250) & Cao–Xu (2026-10, arXiv:2610.32302):** Gives 28 tame (modulator-1) and 34 wild (bilinear 2-variable) polynomial families for $24m+1$.
- **Mihnea–Dumitru (2025, arXiv:2509.00128):** Computational verification up to $10^{18}$ via Salez filters.

---

## 3. Design Criteria for a Genuinely New, Publishable Elementary Family

To avoid the traps above, our target family should satisfy:
1. **Unconditionally infinite prime coverage:** Provably contains infinitely many primes $p \equiv 1 \pmod{24}$ (and specifically infinitely many primes in Mordell's 6 hard classes mod $840$, ideally including $p \equiv 1 \pmod{840}$!), without relying on unproved conjectures like Bunyakovsky.
2. **Non-redundancy / Escape from known families:**
   - Not contained in Mordell's mod-$840$ classes (and not merely a single Salez linear congruence class);
   - Escapes Dahan's fixed-shift obstruction (shift $c$ varies with the parameters) and/or captures primes in Dahan's $c=7$ blind spot and/or Xu/Dahan's wild primes (modulator $a \ge 2$);
   - Distinct from Ghermoul's $p_2$ / Bello-Hernández's $P$ (Type I $u=1$) and from trivial composite-only constructions (Mballa).
3. **Clean elementary algebraic proof + Lean 4 formalization:** Explicit closed-form $(x, y, z)$, elementary proof of positivity/integrality and prime infinitude, plus zero-`sorry` Lean 4 verification in `MathProof/ErdosStraus.lean`.
