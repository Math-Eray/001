# Proof

Evidence for the main statement: UNVERIFIED — No evidence beyond a model's claim.; EMPIRICALLY_SUPPORTED — Computations agree on the tested cases only. Not a proof.; PARTIAL_RESULT — Only part of the statement (or a weaker statement) was established..

> Status labels are produced from MathLab's evidence ledger. A reviewed proof is not a machine-checked proof unless marked FORMALLY_VERIFIED.

\section*{Honesty Notice and Scope of Results}
\textbf{This document does NOT prove the frozen original research statement}
\[
\sigma(n) = 2\,\mathrm{usigma}(n) \implies n \equiv 108 \pmod{216},
\]
\textbf{does NOT obtain the researcher's stretch goal $\omega(c) \ge 6$ for odd powerful cores, and provides NO sorry-free Lean 4 proof of \texttt{mathlab\_main}.}

What is rigorously proved by hand below consists of a reformulation (Lemma L2, which adds no progress toward the target) and four strictly weaker statements:
\begin{itemize}
\item \textbf{Theorem A (Lemma L4):} $c = 108$ is the unique powerful solution with $\omega(c) \le 2$.
\item \textbf{Theorem B (Lemmas L5--L6):} Every odd powerful solution satisfies $\omega(c) \ge 4$.
\item \textbf{Theorem C (Lemma L5(i)):} Every odd powerful solution with $3 \nmid c$ satisfies $\omega(c) \ge 7$.
\item \textbf{Theorem D (Lemma L7):} No odd 4-prime core has support $(3,5,7,p_4)$, and every remaining odd 4-prime core lies in an explicit finite list of prime tuples with $p_4 \le 2377$ (with the off-by-one slip in the $p_3 = 11$, $a_2 = 2$ subcase repaired from $p_4 \le 59$ to $p_4 \le 61$, giving $13$ primes, and every $p_4 - 1 < x$ bound written with its explicit integer floor).
\end{itemize}
All remaining cases---all even cores with $\omega(c) \ge 3$, the remaining bounded odd 4-prime tuples in L7(iii), and all odd cores with $\omega(c) \ge 5$---remain \textbf{unproved}.

\section*{Notation and Assumptions}
Throughout, $n \in \mathbb{Z}_{\ge 1}$, $\sigma(n) = \sum_{d \mid n} d$, and $\mathrm{usigma}(n) = \sigma^*(n) = \sum_{d \mid n,\, \gcd(d, n/d) = 1} d$ (with $\sigma^*(1) = 1$). For a prime $p \ge 2$ and integer $a \ge 1$, define
\[
f(p^a) := \frac{\sigma(p^a)}{\sigma^*(p^a)} = \frac{p^{a+1} - 1}{(p - 1)(p^a + 1)}.
\]
Let $\mathrm{core}(n) := \prod_{p^a \parallel n,\, a \ge 2} p^a$ be the powerful part of $n$ (with $\mathrm{core}(n) = 1$ if $n$ is squarefree). A positive integer $c$ is \emph{powerful} if $c = \mathrm{core}(c)$. We write $\omega(m)$ for the number of distinct prime divisors of $m$ and $v_p(m)$ for the $p$-adic valuation of $m$.

\section*{Lemma L1 (Local Ratio Bounds and Unique Odd-Prime Locking) [Proved]}
\textbf{Statement.} For every prime $p \ge 2$ and integer $a \ge 1$,
\[
f(p^a) = \frac{p}{p-1} - \frac{p+1}{(p-1)(p^a+1)} < \frac{p}{p-1}.
\]
Moreover: (i) $f(p) = 1$ and $f(p^a) > 1$ for $a \ge 2$; (ii) for fixed $p \ge 2$, $f(p^a)$ is strictly increasing in $a \ge 1$ with $\lim_{a\to\infty} f(p^a) = p/(p-1)$; (iii) for fixed $a \ge 2$, $f(p^a)$ is strictly decreasing in $p \ge 2$; (iv) for any rational $T > 1$ with $X = 1/(T-1)$, if an odd prime $p \ge 3$ and integer $a \ge 2$ satisfy $f(p^a) = T$, then $X - \tfrac{1}{3} \le X - \tfrac{1}{p} \le p < X + 1$. Since $[X - \tfrac{1}{3}, X + 1)$ has length $\tfrac{4}{3} < 2$, at most one odd prime $p$ (and at most one exponent $a$, determined by $p^a + 1 = \frac{p+1}{p - (p-1)T}$) can satisfy $f(p^a) = T$.

\textbf{Proof.} Direct simplification gives
\[
\frac{p}{p-1} - \frac{p+1}{(p-1)(p^a+1)} = \frac{p(p^a+1) - (p+1)}{(p-1)(p^a+1)} = \frac{p^{a+1} - 1}{(p-1)(p^a+1)} = f(p^a),
\]
and since $\frac{p+1}{(p-1)(p^a+1)} > 0$, we have $f(p^a) < \frac{p}{p-1}$.
(i) For $a=1$, $f(p) = (p+1)/(p+1) = 1$. For $a \ge 2$, $\sigma(p^a) = 1 + p + \dots + p^a > 1 + p^a = \sigma^*(p^a)$, so $f(p^a) > 1$.
(ii) For fixed $p \ge 2$, $p^a + 1$ strictly increases to $\infty$ with $a$, so $\frac{p+1}{(p-1)(p^a+1)}$ strictly decreases to $0$, proving strict monotonicity and the limit.
(iii) For $a \ge 2$ and integer $x \ge 2$, write $f(x^a) = 1 + 1/h_a(x)$ where
\[
h_a(x) = \frac{(x-1)(x^a+1)}{x^a - x} = (x-1) + r_a(x), \qquad r_a(x) = \frac{x+1}{x(x^{a-2} + \dots + 1)}.
\]
If $a=2$, $h_2(x) = x + 1/x$, so for integers $q > p \ge 2$, $h_2(q) - h_2(p) = (q-p)(1 - 1/(pq)) > 0$. If $a \ge 3$, then $x^{a-2} + \dots + 1 \ge x + 1$, so $0 < r_a(x) \le 1/x \le 1/2$ for all $x \ge 2$; hence for integers $q > p \ge 2$, $h_a(q) - h_a(p) = (q-p) + r_a(q) - r_a(p) > 1 - \tfrac{1}{2} = \tfrac{1}{2} > 0$. Thus $h_a(x)$ is strictly increasing and $f(p^a)$ is strictly decreasing in $p$.
(iv) If $f(p^a) = T > 1$ with $p \ge 3$ and $a \ge 2$, then $1 + \frac{1}{p + 1/p} = f(p^2) \le T < 1 + \frac{1}{p-1}$. Subtracting $1$ and taking reciprocals gives $p - 1 < X \le p + 1/p$, so $X - \tfrac{1}{3} \le X - \tfrac{1}{p} \le p < X + 1$. Distinct odd primes differ by at least $2 > \tfrac{4}{3}$, so at most one odd prime $p$ lies in this interval. Solving $\frac{p}{p-1} - \frac{p+1}{(p-1)(p^a+1)} = T$ uniquely determines $p^a + 1 = \frac{p+1}{p - (p-1)T}$. \hfill$\square$

\section*{Lemma L2 (Problem Reformulation --- adds no progress) [Proved]}
\textbf{Statement.} For every $n \ge 1$: (i) $\sigma(n)/\sigma^*(n) = \sigma(\mathrm{core}(n))/\sigma^*(\mathrm{core}(n))$; (ii) assuming $\sigma(n) = 2\sigma^*(n)$, the conditions (a) $n \equiv 108 \pmod{216}$, (b) $4 \mid n$ and $27 \mid n$, and (c) $\mathrm{core}(n) = 108$ are equivalent. Hence the frozen statement holds if and only if $c = 108$ is the unique powerful solution of $\sigma(c) = 2\sigma^*(c)$.

\textbf{Proof.} Write $n = c s$ with $c = \mathrm{core}(n)$ powerful, $s$ squarefree, and $\gcd(c,s) = 1$.
(i) By multiplicativity and L1(i), $\sigma(n)/\sigma^*(n) = (\sigma(c)/\sigma^*(c)) \prod_{p \mid s} f(p) = \sigma(c)/\sigma^*(c)$.
(ii) Assume $\prod_{p^a \parallel c} f(p^a) = 2$. (c)$\Rightarrow$(a): If $c = 108 = 2^2 \cdot 3^3$, then $\gcd(108,s) = 1$ forces $s = 2m+1$ odd, so $n = 108(2m+1) \equiv 108 \pmod{216}$. (a)$\Rightarrow$(b): Immediate since $4 \mid 108, 216$ and $27 \mid 108, 216$. (b)$\Rightarrow$(c): If $4 \mid n$ and $27 \mid n$, then $v_2(c) \ge 2$ and $v_3(c) \ge 3$. By L1(i)--(ii), $f(2^{v_2(c)}) \ge f(2^2) = 7/5$, $f(3^{v_3(c)}) \ge f(3^3) = 40/28 = 10/7$, and $f(p^{v_p(c)}) > 1$ for any prime $p \ge 5$ dividing $c$. Thus $2 = \prod_{p^a \parallel c} f(p^a) \ge (7/5)(10/7) = 2$, with strict inequality if $v_2(c) \ge 3$, $v_3(c) \ge 4$, or any $p \ge 5$ divides $c$. Therefore $c = 108$. \hfill$\square$

\section*{Lemma L3 (Exact 2-adic Valuation Balance) [Proved]}
\textbf{Statement.} Let $p$ be an odd prime and $a \ge 1$.
(i) $v_2(1 + p^a) = 1$ if $a$ is even, and $v_2(1 + p^a) = v_2(p+1)$ if $a$ is odd.
(ii) $v_2(\sigma(p^a)) = 0$ if $a$ is even, and $v_2(\sigma(p^a)) = v_2(p+1) + v_2(a+1) - 1$ if $a$ is odd.
(iii) For any powerful solution $c$ of $\sigma(c) = 2\sigma^*(c)$ with odd prime-power part $\prod_{i=1}^r p_i^{a_i}$, setting $E = \{i : 2 \mid a_i\}$ ($|E| = r_E$) and $O = \{i : 2 \nmid a_i\}$ ($|O| = r_O = r - r_E$), we have
\[
\sum_{i \in O} (v_2(a_i + 1) - 1) = 1 + r_E, \qquad \text{equivalently} \qquad \sum_{i \in O} v_2(a_i + 1) = 1 + r.
\]
In particular, $r_O \ge 1$, some $i \in O$ has $a_i \equiv 3 \pmod 4$, $\prod_{i \in O} (a_i+1) \ge 2^{1+r}$, and $\max_{i \in O} a_i \ge 2^{\lceil (1+r)/r_O \rceil} - 1$.

\textbf{Proof.} (i) For even $a$, $p^a \equiv 1 \pmod 4$, so $1 + p^a \equiv 2 \pmod 4$ and $v_2(1+p^a) = 1$. For odd $a$, $1 + p^a = (1+p)(1 - p + p^2 - \dots + p^{a-1})$, where the second factor is a sum of $a$ odd integers, hence odd; thus $v_2(1+p^a) = v_2(p+1)$.
(ii) For even $a$, $\sigma(p^a) = 1 + p + \dots + p^a$ is a sum of $a+1$ odd integers, hence odd. For odd $a$, write $a+1 = 2^t m$ with $t = v_2(a+1) \ge 1$ and $m$ odd. Then
\[
\sigma(p^a) = \frac{p^{2^t} - 1}{p - 1} \sum_{j=0}^{m-1} p^{j 2^t} = (p+1) \prod_{u=1}^{t-1} (p^{2^u} + 1) \sum_{j=0}^{m-1} p^{j 2^t}.
\]
The trailing sum has $m$ odd terms and is odd; each $p^{2^u} + 1$ has $v_2 = 1$ by (i). Hence $v_2(\sigma(p^a)) = v_2(p+1) + t - 1$.
(iii) If $2^{a_0} \parallel c$, both $\sigma(2^{a_0}) = 2^{a_0+1} - 1$ and $\sigma^*(2^{a_0}) = 2^{a_0} + 1$ are odd. Taking $v_2$ of $\sigma(c) = 2\sigma^*(c)$ yields $\sum_{i=1}^r (v_2(\sigma(p_i^{a_i})) - v_2(1 + p_i^{a_i})) = 1$. By (i)--(ii), each $i \in E$ contributes $-1$ and each $i \in O$ contributes $v_2(a_i+1) - 1$. Thus $\sum_{i \in O} (v_2(a_i+1) - 1) = 1 + r_E$, and adding $r_O$ gives $\sum_{i \in O} v_2(a_i+1) = 1 + r$. The corollaries follow immediately by pigeonhole. \hfill$\square$

\section*{Lemma L4 (Weaker Statement --- Theorem A: $\omega(c) \le 2$) [Proved]}
\textbf{Statement.} The unique powerful integer $c$ with $\omega(c) \le 2$ satisfying $\sigma(c) = 2\sigma^*(c)$ is $c = 108$.

\textbf{Proof.} If $\omega(c) = 0$, $c = 1$ gives $1 \ne 2$. If $\omega(c) = 1$, $c = p^a$ gives $f(p^a) < p/(p-1) \le 2$. Let $\omega(c) = 2$. If $c = p_1^{a_1} p_2^{a_2}$ is odd ($3 \le p_1 < p_2$), then $f(p_1^{a_1}) f(p_2^{a_2}) < (3/2)(5/4) = 15/8 < 2$. If $c = 2^a q^b$ ($q \ge 3$ prime, $a,b \ge 2$), then L3(iii) with $r=1$ forces $b$ odd with $v_2(b+1) = 2$, so $b \ge 3$. Rearranging $f(2^a) f(q^b) = 2$ gives
\[
f(q^b) - 1 = \frac{2(2^a+1)}{2^{a+1}-1} - 1 = \frac{3}{2^{a+1}-1}.
\]
By L1, since $b \ge 3$, $\frac{q}{q^2-q+1} = f(q^3) - 1 \le f(q^b) - 1 < \frac{1}{q-1}$. Substituting $3/(2^{a+1}-1)$ and taking reciprocals gives
\[
3(q-1) < 2^{a+1} - 1 \le 3(q-1) + \frac{3}{q}.
\]
If $q \ge 5$, then $0 < 3/q < 1$, impossible for an integer $2^{a+1}-1$. Thus $q = 3$, forcing $6 < 2^{a+1}-1 \le 7$, hence $2^{a+1}-1 = 7$ ($a=2$) and $f(3^b) = f(3^3)$ ($b=3$ by L1(ii)). Thus $c = 2^2 \cdot 3^3 = 108$. \hfill$\square$

\section*{Lemma L5 (Weaker Statement --- Theorem C and 3-Prime Support) [Proved]}
\textbf{Statement.} Let $c = \prod_{i=1}^k p_i^{a_i}$ ($3 \le p_1 < \dots < p_k$, $a_i \ge 2$) be an odd powerful core with $\sigma(c) = 2\sigma^*(c)$. (i) If $3 \nmid c$ ($p_1 \ge 5$), then $k \ge 7$. (ii) In all cases $k \ge 3$, and if $k = 3$ then $(p_1, p_2, p_3) \in \{(3,5,7), (3,5,11), (3,5,13)\}$.

\textbf{Proof.} By L1, $2 < \prod_{i=1}^k \frac{p_i}{p_i-1}$. (i) If $p_1 \ge 5$ and $k \le 6$, then $\prod_{i=1}^k \frac{p_i}{p_i-1} \le \frac{5}{4}\cdot\frac{7}{6}\cdot\frac{11}{10}\cdot\frac{13}{12}\cdot\frac{17}{16}\cdot\frac{19}{18} = \frac{323323}{165888} < 2$, contradiction; hence $k \ge 7$. (ii) By L4, $k \ge 3$. For $k = 3$, (i) forces $p_1 = 3$. If $p_2 \ge 7$, $\frac{3}{2}\cdot\frac{7}{6}\cdot\frac{11}{10} = \frac{77}{40} < 2$, so $p_2 = 5$. If $p_3 \ge 17$, $\frac{3}{2}\cdot\frac{5}{4}\cdot\frac{17}{16} = \frac{255}{128} < 2$, so $p_3 \in \{7, 11, 13\}$. \hfill$\square$

\section*{Lemma L6 (Weaker Statement --- Theorem B: $\omega(c) \ge 4$ for Odd Cores) [Proved]}
\textbf{Statement.} No odd powerful core $c$ with $\omega(c) = 3$ satisfies $\sigma(c) = 2\sigma^*(c)$. Combined with L4, every odd powerful solution satisfies $\omega(c) \ge 4$.

\textbf{Proof.} By L5(ii), we eliminate the three triples $(3,5,7)$, $(3,5,11)$, and $(3,5,13)$ using L1(ii).

\textbf{Case 1: $(3,5,7)$.}
If $a_1 = 2$, $f(3^2)\cdot\frac{5}{4}\cdot\frac{7}{6} = \frac{91}{48} < 2$, so $a_1 \ge 3$. If $a_1 \ge 4$, $f(3^4)f(5^2)f(7^2) = \frac{121}{82}\cdot\frac{31}{26}\cdot\frac{57}{50} = \frac{213807}{106600} > 2$, so $a_1 = 3$. Then $f(3^3) = \frac{10}{7}$ forces $f(5^{a_2})f(7^{a_3}) = \frac{7}{5}$. If $a_2 = 2$, $f(5^2)\cdot\frac{7}{6} = \frac{217}{156} < \frac{7}{5}$ ($1085 < 1092$), so $a_2 \ge 3$. Yet $f(5^3)f(7^2) = \frac{26}{21}\cdot\frac{57}{50} = \frac{247}{175} > \frac{7}{5}$, contradiction.

\textbf{Case 2: $(3,5,11)$.}
If $a_1 \le 3$, $f(3^3)\cdot\frac{5}{4}\cdot\frac{11}{10} = \frac{55}{28} < 2$, so $a_1 \ge 4$. If $a_2 = 2$, $\frac{3}{2}f(5^2)\cdot\frac{11}{10} = \frac{1023}{520} < 2$, so $a_2 \ge 3$. If $a_1 \ge 5$, $f(3^5)f(5^3)f(11^2) = \frac{91}{61}\cdot\frac{26}{21}\cdot\frac{133}{122} = \frac{22477}{11163} > 2$, so $a_1 = 4$. Then $f(3^4) = \frac{121}{82}$ forces $f(5^{a_2})f(11^{a_3}) = \frac{164}{121}$. If $a_2 \ge 4$, $f(5^4)f(11^2) = \frac{781}{626}\cdot\frac{133}{122} = \frac{103873}{76372} > \frac{164}{121}$ ($12568633 > 12525008$), so $a_2 = 3$. Then $f(3^4)f(5^3) = \frac{1573}{861}$ forces $f(11^{a_3}) = \frac{1722}{1573}$, impossible since $f(11^2) = \frac{133}{122} < \frac{1722}{1573} < \frac{122}{111} = f(11^3)$.

\textbf{Case 3: $(3,5,13)$.}
If $a_1 \le 4$, $f(3^4)\cdot\frac{5}{4}\cdot\frac{13}{12} = \frac{7865}{3936} < 2$, so $a_1 \ge 5$. If $a_2 = 2$, $\frac{3}{2}f(5^2)\cdot\frac{13}{12} = \frac{31}{16} < 2$, so $a_2 \ge 3$. If $a_2 \ge 4$, $f(3^5)f(5^4)f(13^2) = \frac{91}{61}\cdot\frac{781}{626}\cdot\frac{183}{170} = \frac{213213}{106420} > 2$, so $a_2 = 3$. Then $f(5^3) = \frac{26}{21}$ forces $f(3^{a_1})f(13^{a_3}) = \frac{21}{13}$. If $a_3 = 2$, $\frac{3}{2}f(13^2) = \frac{549}{340} < \frac{21}{13}$ ($7137 < 7140$), so $a_3 \ge 3$. If $a_1 \ge 6$, $f(3^6)f(5^3)f(13^3) = \frac{1093}{730}\cdot\frac{26}{21}\cdot\frac{170}{157} = \frac{483106}{240681} > 2$, so $a_1 = 5$. If $a_3 \ge 4$, $f(3^5)f(5^3)f(13^4) = \frac{338}{183}\cdot\frac{30941}{28562} = \frac{5229029}{2613423} > 2$, so $a_3 = 3$. Finally, $f(3^5)f(5^3)f(13^3) = \frac{57460}{28731} < 2$, contradiction. \hfill$\square$

\section*{Lemma L7 (Weaker Statement --- Theorem D: Odd 4-Prime Cores) [Proved]}
\textbf{Statement.} Let $c = p_1^{a_1}p_2^{a_2}p_3^{a_3}p_4^{a_4}$ ($3 \le p_1 < p_2 < p_3 < p_4$, $a_i \ge 2$) be an odd powerful core with $\sigma(c) = 2\sigma^*(c)$. Then:
(i) $p_1 = 3$ and $p_2 \in \{5, 7\}$. If $p_2 = 7$, then $(p_1,p_2,p_3,p_4)$ is one of the 6 tuples $(3,7,11,p_4)$ with $p_4 \in \{13,17,19,23\}$ or $(3,7,13,p_4)$ with $p_4 \in \{17,19\}$. If $p_2 = 5$, then $p_3 \in \{7,11,13,17,19,23,29\}$.
(ii) No solution has $(p_1,p_2,p_3) = (3,5,7)$ for any prime $p_4 \ge 11$ and any exponents $a_i \ge 2$.
(iii) Every remaining odd 4-prime core has $p_4$ explicitly bounded: $p_4 \le 61$ if $p_3 = 11$ (13 primes; with $(a_1,a_2,a_3) = (4,3,2)$ impossible); for $p_3 = 13$, either ($a_1 \le 3$ and $p_4 \le 29$), or ($a_1 = 4$ and $p_4 \le 1123$), or ($a_1 \ge 5, a_2 = 2$ and $p_4 \le 31$), or ($a_1 \ge 8, a_2 = 3, a_3 = 2$ and $971 \le p_4 \le 2377$) (with $(5,3,3),(5,3,2),(6,3,2),(7,3,2)$ impossible); $p_4 \le 251$ if $p_3 = 17$; $p_4 \le 89$ if $p_3 = 19$ (16 primes); $p_4 \le 47$ if $p_3 = 23$ (6 primes); $p_4 = 31$ if $p_3 = 29$ (1 prime).

\textbf{Proof of (i).} By L5(i), $p_1 = 3$. If $p_2 \ge 11$, $\frac{3}{2}\cdot\frac{11}{10}\cdot\frac{13}{12}\cdot\frac{17}{16} = \frac{2431}{1280} < 2$, so $p_2 \in \{5, 7\}$. If $p_2 = 7$, we need $\frac{p_3}{p_3-1}\frac{p_4}{p_4-1} > \frac{8}{7}$; for $p_3 \ge 17$, $\frac{17}{16}\cdot\frac{19}{18} = \frac{323}{288} < \frac{8}{7}$, so $p_3 \in \{11, 13\}$. If $p_3 = 13$, $\frac{p_4}{p_4-1} > \frac{96}{91} = 1 + \frac{5}{91}$ gives $p_4 - 1 < \frac{91}{5} = 18 + \frac{1}{5}$, so $p_4 - 1 \le 18$, hence $p_4 \le 19$, giving $p_4 \in \{17, 19\}$. If $p_3 = 11$, $\frac{p_4}{p_4-1} > \frac{80}{77} = 1 + \frac{3}{77}$ gives $p_4 - 1 < \frac{77}{3} = 25 + \frac{2}{3}$, so $p_4 - 1 \le 25$, hence $p_4 \le 26$, and by primality $p_4 \in \{13, 17, 19, 23\}$. If $p_2 = 5$, we need $\frac{p_3}{p_3-1}\frac{p_4}{p_4-1} > \frac{16}{15}$; for $p_3 \ge 31$, $\frac{31}{30}\cdot\frac{37}{36} = \frac{1147}{1080} < \frac{16}{15}$, so $p_3 \in \{7,11,13,17,19,23,29\}$.

\textbf{Proof of (ii).} Suppose $(p_1,p_2,p_3) = (3,5,7)$. By L6 Case 1, $f(3^4)f(5^2)f(7^2) > 2$, so $a_1 \in \{2, 3\}$.

\emph{Subcase (ii-A): $a_1 = 3$.} By L6 Case 1, $f(3^3)f(5^3)f(7^2) = \frac{494}{245} > 2$, so $a_2 = 2$. Then $f(3^3)f(5^2) = \frac{155}{91}$ forces $f(7^{a_3})f(p_4^{a_4}) = \frac{182}{155}$.
\begin{itemize}
\item $a_3 = 2$: $f(p_4^{a_4}) = \frac{1820}{1767} = 1 + \frac{53}{1767}$ gives $p_4 - 1 < \frac{1767}{53} = 33 + \frac{18}{53}$, so $p_4 - 1 \le 33$, $p_4 \le 34$, hence $p_4 \le 31$; yet $f(p_4^{a_4}) \ge f(31^2) = \frac{993}{962} > \frac{1820}{1767}$ ($1754631 > 1750840$), contradiction.
\item $a_3 = 3$: $f(p_4^{a_4}) = \frac{3913}{3875} > \frac{103}{102}$ gives $p_4 - 1 < 102$, so $p_4 - 1 \le 101$, $p_4 \le 102$, hence $p_4 \le 101$; yet $f(p_4^{a_4}) \ge f(101^2) = \frac{10303}{10202} > \frac{3913}{3875}$ ($39924125 > 39920426$), contradiction.
\item $a_3 \ge 4$: $f(7^{a_3}) < \frac{7}{6}$ gives $f(p_4^{a_4}) > \frac{156}{155}$, so $p_4 - 1 < 155$, $p_4 - 1 \le 154$, $p_4 \le 155$, hence $p_4 \le 151$. Also $f(7^{a_3}) \ge f(7^4) = \frac{2801}{2402}$ gives $f(p_4^{a_4}) \le \frac{437164}{434155} < f(139^2) = \frac{19461}{19322}$, forcing $p_4 \in \{149, 151\}$. For $p_4 = 149$: $\gcd(182,155) = 1$ and $31 \mid 155$ force $31 \mid (7^{a_3}+1)(149^{a_4}+1)$, impossible since $7^3 \equiv 2 \pmod{31}$ and $149 \equiv 25 \pmod{31}$ satisfy $7^{15} \equiv 149^{15} \equiv 1 \pmod{31}$. For $p_4 = 151$: $f(151^2) \le f(151^{a_4}) < \frac{151}{150}$ forces $\frac{5460}{4681} < f(7^{a_3}) \le \frac{592852}{508245}$, contradicting $f(7^4) = \frac{2801}{2402} < \frac{5460}{4681}$ and $f(7^5) = \frac{2451}{2101} > \frac{592852}{508245}$.
\end{itemize}

\emph{Subcase (ii-B): $a_1 = 2$.} Here $f(5^{a_2})f(7^{a_3})f(p_4^{a_4}) = \frac{20}{13}$. If $p_4 \ge 23$, $\frac{5}{4}\cdot\frac{7}{6}\cdot\frac{23}{22} = \frac{805}{528} < \frac{20}{13}$, so $p_4 \in \{11, 13, 17, 19\}$.
\begin{itemize}
\item $p_4 = 11$: $f(5^2)\frac{7}{6}\frac{11}{10} = \frac{2387}{1560} < \frac{20}{13}$ forces $a_2 \ge 3$, while $f(5^3)f(7^2)f(11^2) = \frac{4693}{3050} > \frac{20}{13}$, contradiction.
\item $p_4 = 13$: $f(5^2)\frac{7}{6}\frac{13}{12} = \frac{217}{144} < \frac{20}{13}$ forces $a_2 \ge 3$; $f(5^3)f(7^3)f(13^2) = \frac{7930}{5117} > \frac{20}{13}$ forces $a_3 = 2$, so $f(5^{a_2})f(13^{a_4}) = \frac{1000}{741}$. Then $f(5^3)\frac{13}{12} = \frac{169}{126} < \frac{1000}{741}$ forces $a_2 \ge 4$, $\frac{5}{4}f(13^2) = \frac{183}{136} < \frac{1000}{741}$ forces $a_4 \ge 3$, and $f(5^4)f(13^3) = \frac{66385}{49141} > \frac{1000}{741}$, contradiction.
\item $p_4 = 17$: $f(5^3)\frac{7}{6}\frac{17}{16} = \frac{221}{144} < \frac{20}{13}$ forces $a_2 \ge 4$; $\frac{5}{4}f(7^2)\frac{17}{16} = \frac{969}{640} < \frac{20}{13}$ forces $a_3 \ge 3$; $f(5^4)f(7^4)f(17^2) = \frac{671587247}{436059080} > \frac{20}{13}$ forces $a_3 = 3$; $f(5^4)f(7^3)f(17^3) = \frac{5662250}{3674307} > \frac{20}{13}$ forces $a_4 = 2$. Then $f(5^{a_2}) = \frac{4988}{3991}$, contradicting $f(5^5) = \frac{651}{521} < \frac{4988}{3991} < \frac{19531}{15626} = f(5^6)$.
\item $p_4 = 19$: $f(5^4)\frac{7}{6}\frac{19}{18} = \frac{103873}{67608} < \frac{20}{13}$ forces $a_2 \ge 5$; $\frac{5}{4}f(7^3)\frac{19}{18} = \frac{2375}{1548} < \frac{20}{13}$ forces $a_3 \ge 4$; $\frac{5}{4}\frac{7}{6}f(19^2) = \frac{4445}{2896} < \frac{20}{13}$ forces $a_4 \ge 3$. If $a_2 = 5$: (a) $a_3 = 4$ gives $f(5^5)f(7^4)\frac{19}{18} = \frac{11548523}{7508652} < \frac{20}{13}$; (b) $a_3 = 5, a_4 = 3$ gives $f(5^5)f(7^5)f(19^3) = \frac{82515366}{53636429} < \frac{20}{13}$; (c) $a_3 = 5, a_4 \ge 4$ uses $f(19^4) > \frac{2111}{2000}$ to give $f(5^5)f(7^5)f(19^4) > \frac{3368313711}{2189242000} > \frac{20}{13}$; (d) $a_3 \ge 6, a_4 \ge 3$ uses $f(7^6) > \frac{23333}{20000}$ to give $f(5^5)f(7^6)f(19^3) > \frac{392764389}{255290000} > \frac{20}{13}$. Thus $a_2 \ge 6$. Using $f(5^6) > \frac{12499}{10000}$ and $f(19^4) > \frac{94999}{90000}$: $a_3 \ge 5$ gives $f(5^6)f(7^5)f(19^3) > \frac{5544943869}{3603215000} > \frac{20}{13}$, so $a_3 = 4$; $a_4 \ge 4$ gives $f(5^6)f(7^4)f(19^4) > \frac{3325886395301}{2161800000000} > \frac{20}{13}$, so $a_4 = 3$. Yet $\frac{5}{4}f(7^4)f(19^3) = \frac{2534905}{1647772} < \frac{20}{13}$, contradiction.
\end{itemize}

\textbf{Proof of (iii).} For $p_2 = 5$ and $p_3 \in \{17,19,23,29\}$, $\frac{p_4}{p_4-1} > 1 + \frac{p_3-16}{15 p_3}$ gives $p_4 - 1 < \frac{15 p_3}{p_3 - 16}$:
\begin{itemize}
\item $p_3 = 17$: $p_4 - 1 < 255 \implies p_4 - 1 \le 254 \implies p_4 \le 255$, hence $p_4 \le 251$.
\item $p_3 = 19$: $p_4 - 1 < 95 \implies p_4 - 1 \le 94 \implies p_4 \le 95$, hence $p_4 \le 89$ ($16$ primes).
\item $p_3 = 23$: $p_4 - 1 < \frac{345}{7} = 49 + \frac{2}{7} \implies p_4 - 1 \le 49 \implies p_4 \le 50$, hence $p_4 \le 47$ ($6$ primes).
\item $p_3 = 29$: $p_4 - 1 < \frac{435}{13} = 33 + \frac{6}{13} \implies p_4 - 1 \le 33 \implies p_4 \le 34$, hence $p_4 = 31$ ($1$ prime).
\end{itemize}
For $(3,5,11,p_4)$: by L6 Case 2, $f(3^5)f(5^3)f(11^2) > 2$, so either $a_1 \le 3$, $a_2 = 2$, or ($a_1 = 4, a_2 \ge 3$). If $a_1 \le 3$, $f(p_4^{a_4}) > \frac{56}{55}$ gives $p_4 - 1 < 55 \implies p_4 - 1 \le 54 \implies p_4 \le 55$, hence $p_4 \le 53$. If $a_2 = 2$, $f(p_4^{a_4}) > \frac{1040}{1023} = 1 + \frac{17}{1023}$ gives $p_4 - 1 < \frac{1023}{17} = 60 + \frac{3}{17}$, so $p_4 - 1 \le 60$, hence $p_4 \le 61$ (13 primes: $13,17,19,23,29,31,37,41,43,47,53,59,61$; indeed $\frac{61}{60} > \frac{1040}{1023} > \frac{67}{66}$). If $a_1 = 4, a_2 \ge 3$, L6 Case 2 forces $(a_1,a_2,a_3) = (4,3,2)$, so $f(p_4^{a_4}) = \frac{30012}{29887} = 1 + \frac{125}{29887}$ and $X = \frac{29887}{125} = 239.096$. By L1(iv), $p_4 = 239$ and $239^{a_4}+1 = \frac{240 \cdot 29887}{137}$, not an integer since $137$ is prime, $137 \nmid 240$, and $29887 \equiv 21 \pmod{137}$.

For $(3,5,13,p_4)$: partition $\mathbb{Z}_{\ge 2}^3$ into (a1) $a_1 \le 3$; (a2) $a_1 = 4$; (b) $a_1 \ge 5, a_2 = 2$; (c) $a_1 \ge 5, a_2 = 3, a_3 = 2$; (d) $(5,3,3)$; and (e1)--(e3) which exceed $2$ by L6 Case 3. In (a1), $f(p_4^{a_4}) > \frac{336}{325} = 1 + \frac{11}{325}$ gives $p_4 - 1 < \frac{325}{11} = 29 + \frac{6}{11} \implies p_4 - 1 \le 29 \implies p_4 \le 30$, hence $p_4 \le 29$. In (a2), $f(p_4^{a_4}) > \frac{7872}{7865} = 1 + \frac{7}{7865}$ gives $p_4 - 1 < \frac{7865}{7} = 1123 + \frac{4}{7} \implies p_4 - 1 \le 1123 \implies p_4 \le 1124$, hence $p_4 \le 1123$. In (b), $f(p_4^{a_4}) > \frac{32}{31}$ gives $p_4 - 1 < 31 \implies p_4 - 1 \le 30 \implies p_4 \le 31$. In (d), $f(p_4^{a_4}) = \frac{28731}{28730}$ gives $X = 28730$, forcing $p_4 = 28730$ (even) by L1(iv), impossible. In (c), $\frac{3}{2}f(5^3)f(13^2) = \frac{2379}{1190}$ gives $p_4 - 1 < 2379 \implies p_4 - 1 \le 2378 \implies p_4 \le 2379$, hence $p_4 \le 2377$. By L1(iv), $a_1 = 5$ gives $X = 169$ ($p_4 = 169 = 13^2$, composite); $a_1 = 6$ gives $X = \frac{866749}{1951} = 444 + \frac{505}{1951}$ ($p_4 \in \{444, 445\}$, composite); $a_1 = 7$ gives $X = \frac{65026}{67} = 970 + \frac{36}{67}$ ($p_4 = 971$, $971^{a_4}+1 = 1755702$, impossible since $971^2+1 < 1755702 < 971^3+1$). For $a_1 \ge 8$, $f(p_4^2) \le f(p_4^{a_4}) < \frac{65093}{65026} < 1 + \frac{1}{970} < f(967^2)$, forcing $971 \le p_4 \le 2377$. \hfill$\square$

\section*{Open Barrier (Unproved Cases)}
The frozen statement $\sigma(n) = 2\,\mathrm{usigma}(n) \implies n \equiv 108 \pmod{216}$ (step S7) and the stretch goal $\omega(c) \ge 6$ for odd cores remain \textbf{unproved}. Specifically: (1) even powerful cores with $\omega(c) \ge 3$ are untreated; (2) the remaining bounded odd 4-prime tuples in L7(iii) (up to $p_4 \le 2377$) are not eliminated; (3) odd cores with $\omega(c) \ge 5$ are untreated; (4) no uniform obstruction across arbitrary $\omega(c)$ is established; and (5) no sorry-free Lean 4 proof of \texttt{mathlab\_main} exists.

## Known limitations

- The frozen original research statement sigma(n) = 2*usigma(n) => n = 108 (mod 216) is NOT proved (and no counterexample is found). By L2 it is equivalent to c = 108 being the unique powerful solution, which remains open across all even cores with omega(c) >= 3 and all odd cores with omega(c) >= 4.
- Only strictly weaker statements are proved: Theorem A (c = 108 is unique for omega(c) <= 2), Theorem B (every odd powerful core satisfies omega(c) >= 4), Theorem C (every odd powerful core with 3 not dividing c satisfies omega(c) >= 7), and Theorem D (impossibility of (3,5,7,p_4) and explicit finite prime bounds p_4 <= 2377 for remaining odd 4-prime cores, including the repaired bound p_4 <= 61 for p_3 = 11).
- The researcher's stretch goal omega(c) >= 6 for odd cores is NOT obtained: the remaining bounded odd 4-prime tuples in L7(iii) are not eliminated, and odd 5-prime cores (omega(c) = 5) are neither bounded nor eliminated.
- No sorry-free Lean 4 proof of the locked theorem mathlab_main (or of the weaker Theorems A-D) is provided.
- The exact-rational SymPy audit in computationsRequested is pending execution by the harness to confirm all arithmetic in L4-L7 (iss_51d5b1969b2f47d7).