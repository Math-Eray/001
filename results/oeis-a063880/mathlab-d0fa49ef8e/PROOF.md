# Proof

Evidence for the main statement: UNVERIFIED — No evidence beyond a model's claim.; EMPIRICALLY_SUPPORTED — Computations agree on the tested cases only. Not a proof.; PARTIAL_RESULT — Only part of the statement (or a weaker statement) was established..

> Status labels are produced from MathLab's evidence ledger. A reviewed proof is not a machine-checked proof unless marked FORMALLY_VERIFIED.

\section*{Partial Results and Explicit Repair Summary for $\sigma(n) = 2\,\mathrm{usigma}(n) \implies n \equiv 108 \pmod{216}$}

\textbf{Honesty Notice.} This document does \emph{not} prove the original research statement
\[
\forall n \in \mathbb{Z}_{\ge 1},\qquad \sigma(n) = 2\,\sigma^*(n) \implies n \equiv 108 \pmod{216}
\]
or the locked Lean theorem \texttt{mathlab\_main}. Steps S7, S8, and S9 remain \textbf{unproved} (addressing \texttt{iss\_f622cec11e934ca9} honestly: the remaining content is the open OEIS A063880 conjecture for arbitrary $\omega(\mathrm{core}(n))$, for which no proof or counterexample is supplied here). Only the strictly weaker elementary theorems S4 (Lemma L6) and S4b (Lemma L9) and the structural lemmas L1--L5 are marked \textbf{proved}. Per \texttt{iss\_0f6df35314d94e51}, the unformalized computer-assisted case analyses L7/S5 and L8/S6 are relabeled \textbf{unproved}. Per \texttt{iss\_c968639888994c07}, the equivalence in Lemma L2 is stated with explicit hypothesis scoping.

\subsection*{Assumptions and Notation}
We take $n \in \mathbb{Z}_{\ge 1}$ and interpret $\mathrm{usigma}(n) = \sigma^*(n) = \sum_{d \mid n,\ \gcd(d, n/d)=1} d$ (with $\sigma^*(1) = 1$). For prime $p$ and $a \ge 1$, set
\[
f(p^a) := \frac{\sigma(p^a)}{\sigma^*(p^a)} = \frac{p^{a+1}-1}{(p-1)(p^a+1)}, \qquad \mathrm{core}(n) := \prod_{\substack{p^a \parallel n \\ a \ge 2}} p^a.
\]

\subsection*{Proved Structural Reductions (L1--L5)}

\paragraph{Lemma L1 (proved).} For every prime $p$ and $a \ge 1$,
\[
f(p^a) = \frac{p}{p-1} - \frac{p+1}{(p-1)(p^a+1)}.
\]
Hence $f(p) = 1$, $a \mapsto f(p^a)$ is strictly increasing on $\mathbb{Z}_{\ge 1}$, and $1 < f(p^a) < p/(p-1)$ for all $a \ge 2$. By multiplicativity of $\sigma$ and $\sigma^*$, for every $n \ge 1$,
\[
\sigma(n) = 2\sigma^*(n) \iff \prod_{p^a \parallel \mathrm{core}(n)} f(p^a) = 2 \iff \sigma(\mathrm{core}(n)) = 2\sigma^*(\mathrm{core}(n)),
\]
and no squarefree $n$ is a solution.

\paragraph{Lemma L2 (proved; repaired per \texttt{iss\_c968639888994c07}).} Let $n \ge 1$ satisfy $\sigma(n) = 2\sigma^*(n)$. Then the following are equivalent: (i) $n \equiv 108 \pmod{216}$; (ii) $v_2(n) = 2$ and $v_3(n) \ge 3$; (iii) $4 \mid n$ and $27 \mid n$; (iv) $\mathrm{core}(n) = 108$. \emph{Proof:} (i) $\iff$ (ii) follows from CRT on $216 = 8 \cdot 27$; (ii) $\implies$ (iii) is immediate; (iii) $\implies$ (iv) follows from $2 = \prod_{p^a \parallel n} f(p^a) \ge f(2^2) f(3^3) = \frac{7}{5}\cdot\frac{10}{7} = 2$ and strict monotonicity in L1; (iv) $\implies$ (i) follows because $n = 108m$ with $\gcd(m,6)=1$ implies $2 \mid (m-1)$, so $216 \mid (n - 108)$.

In particular, for every powerful integer $c \ge 1$, $c$ satisfies $\sigma(c) = 2\sigma^*(c)$ and $c \equiv 108 \pmod{216}$ if and only if $c = 108$ (since $108$ is powerful, $108 \equiv 108 \pmod{216}$, and $\sigma(108) = 280 = 2\sigma^*(108)$; conversely, (i) $\implies$ (iv) under $\sigma(c)=2\sigma^*(c)$ gives $c = \mathrm{core}(c) = 108$). Combining this with Lemma L1 (that $n \ge 1$ solves $\sigma(n) = 2\sigma^*(n)$ iff its powerful part $\mathrm{core}(n)$ solves the same equation), the original statement is equivalent to $108$ being the unique powerful positive integer $c$ with $\sigma(c) = 2\sigma^*(c)$.

\paragraph{Lemma L3 (proved).} For every prime $p$ and $a \ge 1$, $v_2(f(2^a)) = 0$ and for odd $p$, $v_2(f(p^a)) = v_2(a+1) - 1$. Thus any solution $n$ satisfies $\sum_{p^a \parallel \mathrm{core}(n),\ p\text{ odd}} (v_2(a+1) - 1) = 1$.

\paragraph{Lemma L4 (proved).} If $c = \prod_{i=1}^k p_i^{a_i}$ ($a_i \ge 2$) satisfies $\sigma(c) = 2\sigma^*(c)$, then for each $j$, $D_j := 2\prod_{i \ne j}(p_i^{a_i}+1) - \prod_{i \ne j}\sigma(p_i^{a_i})$ satisfies $D_j > 0$ and $p_j \mid D_j$.

\paragraph{Lemma L5 (proved).} For prime $p$ and $k \ge 1$, $g(p,k) := \gcd(\sigma(p^k), p^k+1)$ is $1$ for even $k$ and $p+1$ for odd $k$. With $A(p,k) = \sigma(p^k)/g(p,k)$ and $B(p,k) = (p^k+1)/g(p,k)$, any powerful solution satisfies $B(p_j, a_j) \mid \prod_{i \ne j} A(p_i, a_i)$ for every $j$.

\subsection*{Proved Strictly Weaker Theorems (S4 and S4b)}

\paragraph{Restricted Theorem A (L6/S4, proved — strictly weaker than original statement).} If $\sigma(n) = 2\sigma^*(n)$ and $\omega(\mathrm{core}(n)) \le 2$, then $\mathrm{core}(n) = 108$ and $n \equiv 108 \pmod{216}$. \emph{Proof:} By L1, $k = \omega(\mathrm{core}(n)) \notin \{0, 1\}$, so $\mathrm{core}(n) = p^a q^b$ ($p < q$, $a,b \ge 2$). If $p \ge 3$ then $f(p^a)f(q^b) < \frac{3}{2}\cdot\frac{5}{4} = \frac{15}{8} < 2$, so $p = 2$. Lemma L4 gives $q \mid D_2 = 2(2^a+1) - (2^{a+1}-1) = 3$, hence $q = 3$. If $b \ge 3$ then $4 \mid c$ and $27 \mid c$, so L2 yields $c = 108$. If $b = 2$ then $f(2^a) = 2/(13/10) = 20/13$, giving $6 \cdot 2^a = 33$, impossible by parity.

\paragraph{Restricted Theorem B1 (L9/S4b, proved — strictly weaker than original statement).} If $\sigma(n) = 2\sigma^*(n)$ and $\gcd(\mathrm{core}(n), 6) = 1$, then $\omega(\mathrm{core}(n)) \ge 7$. \emph{Proof:} If $\omega(\mathrm{core}(n)) \le 6$, then all prime factors of $\mathrm{core}(n)$ are $\ge 5$, giving $2 < \frac{5}{4}\cdot\frac{7}{6}\cdot\frac{11}{10}\cdot\frac{13}{12}\cdot\frac{17}{16}\cdot\frac{19}{18} = \frac{323323}{165888} < 2$, contradiction.

\subsection*{Unproved / Open Components (S5--S9)}
\begin{itemize}
\item \textbf{S5 (L7) and S6 (L8) [unproved, relabeled per \texttt{iss\_0f6df35314d94e51}]:} Unformalized computer-assisted case analyses for odd $3$-prime cores and parameter bounds on even $3$-prime cores; not counted as proved without machine-checked verification of their partitions and estimates.
\item \textbf{S7 and S8 [unproved, open per \texttt{iss\_f622cec11e934ca9}]:} Eliminating all even $3$-prime cores and all powerful cores with $\omega(c) \ge 4$ remains open.
\item \textbf{S9 [unproved]:} The original research statement and locked Lean theorem \texttt{mathlab\_main} remain unproved.
\end{itemize}

## Known limitations

- The original research statement (for all n >= 1, sigma(n) = 2*usigma(n) => n = 108 (mod 216)) is NOT proved here; it remains open (iss_f622cec11e934ca9) because S7 (even 3-prime cores) and S8 (all cores with omega(core(n)) >= 4) have no known proof via the elementary tools L1-L5 and no counterexample is known.
- Only strictly weaker statements are proved here: (1) Restricted Theorem A (L6/S4): sigma(n) = 2*sigma*(n) and omega(core(n)) <= 2 => core(n) = 108 and n = 108 (mod 216); (2) Restricted Theorem B1 (L9/S4b): sigma(n) = 2*sigma*(n) and gcd(core(n), 6) = 1 => omega(core(n)) >= 7; together with the structural reductions L1-L5.
- Per iss_0f6df35314d94e51, the unformalized computer-assisted weaker results L7/S5 (odd cores with omega <= 3) and L8/S6 (partial parameter bounds on even 3-prime cores) are now explicitly marked 'unproved' rather than 'proved' pending formal verification of their partitions and chained estimates.
- No sorry-free Lean 4 formalization of mathlab_main is possible while S7 and S8 remain open.