# Proof

Evidence for the main statement: UNVERIFIED — No evidence beyond a model's claim.; EMPIRICALLY_SUPPORTED — Computations agree on the tested cases only. Not a proof.; PARTIAL_RESULT — Only part of the statement (or a weaker statement) was established..

> Status labels are produced from MathLab's evidence ledger. A reviewed proof is not a machine-checked proof unless marked FORMALLY_VERIFIED.

\section*{Partial Proof and Repaired Certification Framework for the 2--3 Curling Number Conjecture}

\textbf{Status.} This artifact proves Lemmas~L1--L10, L11, L11b, and L11c under Assumptions~A1--A4, establishing universal linear termination for all seeds with $r_0(S_0) \le \lfloor (n-1)/2 \rfloor$, constant termination $\tau(S_0) \le 12$ when additionally $s_0(S_0) \le \lfloor (n-1)/2 \rfloor$, exact run-length transition laws for $33$-free seeds, and a complete suffix-tree coverage certification theorem. Clauses~A (L12a), B1 (L12b), and B2 (L12c) of the original statement remain \textbf{unproved}.

\subsection*{Assumptions and Definitions}
Let $S_0 \in \{2,3\}^n$ ($n \ge 1$), $\mathrm{cn}(S) = \max\{k \ge 1 : S = X Y^k,\ Y \neq \varepsilon\}$, $S_{m+1} = S_m \,\mathrm{cn}(S_m)$, $c_m = \mathrm{cn}(S_m)$, and $\tau(S_0) = \min\{t \ge 0 : c_t = 1\}$ (with $\tau(S_0) = +\infty$ if $c_t \ge 2$ for all $t \ge 0$). Alignment of this internal convention with OEIS~A094004 and Chaffin--Linderman--Sloane--Wilks (2013) is not assumed. For a surviving prefix with $c_0,\dots,c_{T-1} \ge 2$, write $W[1..n+T]$ with $W[1..n]=S_0$ and $W[n+m+1]=c_m$. Let $r_0(S_0) = \max(\{0\} \cup \{i \in [3,n] : S_0[i-2..i]=222\})$ and $s_0(S_0) = \max(\{0\} \cup \{i \in [2,n] : S_0[i-1..i]=33\})$.

\subsection*{Proved Structural and Termination Results (L1--L9)}
\begin{itemize}
\item \textbf{L1--L3 (Alphabet, No $333$, Cube-Shift).} If $T \ge 2$ and $c_0,\dots,c_{T-1} \ge 2$, then $W[1..n+T-1] \in \{2,3\}^{n+T-1}$, no prefix $W[1..L]$ ($n \le L \le n+T-2$) ends in $Y^4$, no $333$ ends in $[\max(3,n), n+T-3]$, and any suffix cube $Y^3$ ending at $L \in [n, n+T-3]$ with $Y[1]=3$ forces $W[L+1..L+2]=33$ and (for $L \le n+T-6$) excludes $Y=3$ and $Y[1..2]=33$.
\item \textbf{L4 (Doubling, Framing, and Spacing).} Every tail $222$ at $L \in [n+1,n+T-2]$ is followed by $3$, framed as $32223$ ($L \ge 4$), satisfies $L \le 2L'+1$ for an earlier $2223$ ending at $L'+1$ ($L' \le L-4$), and cannot repeat four times at spacing $4$; every tail $33$ at $L \in [n+1,n+T-4]$ is followed by $2$, framed as $2332$ ($L \ge 3$), satisfies $L \le 2L'+1$ for an earlier $332$ ending at $L'+1$ ($L' \le L-3$), and cannot repeat three times at spacing $3$ within $s_1+7 \le n+T-6$. Thus $r_0(S_0) \le \lfloor(n-1)/2\rfloor$ excludes $222$ from $[r_0(S_0)+1,n+T-2]$, and $s_0(S_0) \le \lfloor(n-1)/2\rfloor$ excludes $33$ from $[s_0(S_0)+1,n+T-4]$.
\item \textbf{L5--L7 ($22$-Exclusion and Recurrence).} In any $222$-free window $[M,R] \subseteq [1,n+T-2]$, $22$ is excluded from $[\lceil 3M_1/2\rceil, \min(R-1,n+T-6)]$ where $M_1 = \max(n,\lceil 3M/2\rceil)$; any $22$-free window $[A,U] \subseteq [n,n+T-6]$ satisfies $U \le \lceil 3A/2\rceil + 11$.
\item \textbf{L8--L9 (Linear and Constant Bounds; Universal $222$ Recurrence).} If $r_0(S_0) \le \lfloor(n-1)/2\rfloor$, then $\tau(S_0) \le \lceil \tfrac{3}{2}\lceil \tfrac{3}{2}n\rceil\rceil - n + 17 \le \tfrac{5}{4}n + 19$. If additionally $s_0(S_0) \le \lfloor(n-1)/2\rfloor$, then $\tau(S_0) \le 12$. For arbitrary $S_0 \in \{2,3\}^n$, if $T \ge 2$, $c_0,\dots,c_{T-1} \ge 2$, $M \ge n$, $M_1=\lceil 3M/2\rceil$, $M_2=\lceil 3M_1/2\rceil$, $M_3=\lceil 3M_2/2\rceil$, and $n+T \ge M_3+18$, then some $222$ ends in $[M, M_3+13]$. In particular, if for every $T \ge 0$ with $c_0,\dots,c_{T-1} \ge 2$ no $222$ ends in $[n+1, \min(2r_0(S_0)+1, n+T-2)]$, then $\tau(S_0) \le \lceil \tfrac{3}{2}\lceil \tfrac{3}{2}\lceil \tfrac{3}{2}(n+1)\rceil\rceil\rceil - n + 17$.
\end{itemize}

\subsection*{Proved $33$-Free Run-Length Reduction (L10)}
Let $S_0 \in \{2,3\}^n$ be $33$-free, with $k_0$ equal to the number of $3$s in $W[1..n-1]$ and $G(U)=(g_0,\dots,g_k)$ the run-length encoding of a $33$-free $3$-ending word $U = 2^{g_0}3 \cdots 2^{g_k}3$. Then:
(i) if $T \ge 4$ and $c_0,\dots,c_{T-1} \ge 2$, $W[1..n+T-4]$ is $33$-free;
(ii) if $T \ge 6$, $c_0,\dots,c_{T-1} \ge 2$, and $L \in [n, n+T-6]$ has $W[L+1]=3$, every suffix cube $Y^3$ of $W[1..L]$ satisfies $Y[1]=Y[|Y|]=2$;
(iii) if $m \ge 1$ is least with $c_m=1$ and $S_m \in \{2,3\}^{n+m}$ is $33$-free, then $W[n+m]=3$;
(iv) if $T \ge 6$, $c_0,\dots,c_{T-1} \ge 2$, and $L \in [n,n+T-6]$ has $W[L]=3$, then $W[L+1]=2$, $G(W[1..L])$ \emph{has no left-relaxed suffix cube} (internal cubes are not excluded), and $G(W[1..L])$ ends in a left-relaxed suffix square, while every strictly-tail block $B_j$ ($j > k_0$) closing in $[n+1,n+T-4]$ has $g_j \in \{1,2,3\}$;
(v) if $T \ge 8$, $c_0,\dots,c_{T-1} \ge 2$, and $L \in [n,n+T-8]$ has $W[L]=3$, then the next block $B_{k+1}=2^{g_{k+1}}3$ closes at $L+g_{k+1}+1 \le n+T-4$ with $g_{k+1}=1$ iff $W[1..L]2$ ends in a cube, $g_{k+1}=2$ iff $g_{k+1}\neq 1$ and $W[1..L]22$ ends in a cube, and $g_{k+1}=3$ otherwise.

\subsection*{Repaired Suffix-Tree Certification Framework (D5, L11, L11b, L11c)}
\begin{itemize}
\item \textbf{L11 (Sufficient Suffix-Stability Criterion).} For $1 \le d \le n$ and $V \in \{2,3\}^d$ with $\tau(V) < \infty$, if for every $0 \le m \le \tau(V)$ and every integer $p$ with $(d+m)/(k_m+1) < p \le (n+m)/(k_m+1)$ there exists $i \in \{p+1,\dots,d+m\}$ with $V_m[i] \neq V_m[i-p]$, then $\tau(PV) = \tau(V)$ for all $P \in \{2,3\}^{n-d}$. (This condition is sufficient, not necessary: e.g., $V=32222$ at $n=11$ is suffix-stable via the binary prefix alphabet without satisfying L11 at $m=1, p=6$.)
\item \textbf{L11b (Boundary-Safe Suffix Pruning).} Let $q = \lfloor(n-1)/2\rfloor$, $c = n - d \le q$, and $V \in \{2,3\}^d$. If $V[j-2..j] \neq 222$ for all $j \in [\max(3,q+1-c),d]$, $V[1]=3$ whenever $c=q \ge 2$, and $V[1..2] \neq 22$ whenever $c \in \{q-1,q\}$, $c \ge 1$, $d \ge 2$, then $r_0(PV) \le q$ and L8(a) applies to all $P \in \{2,3\}^c$. If $V[j-1..j] \neq 33$ for all $j \in [\max(2,q+1-c),d]$ and $V[1]=2$ whenever $c=q \ge 1$, then $s_0(PV) \le q$, so combining both gives $\tau(PV) \le 12$ via L9.
\item \textbf{L11c (Complete Suffix-Tree Coverage).} Let $\mathcal{T}$ be a finite rooted binary tree labeled by words in $\{2,3\}^*$ such that (T1) the root is $\varepsilon$, (T2) every internal node $V$ satisfies $|V| < n$ and has exact children $2V$ and $3V$, and (T3) the root $\varepsilon$ is internal (hence every leaf satisfies $1 \le |V| \le n$). By structural induction, the leaf cylinders $\mathrm{Cyl}_n(V) = \{PV : P \in \{2,3\}^{n-|V|}\}$ partition $\{2,3\}^n$. If every leaf carries a valid certificate of Type~C1 (exact trace at $|V|=n$ with $k_m \ge 2$ for $m < t_V$ and $k_{t_V}=1$), Type~C2 ($1 \le |V| < n$, exact trace with $k_m \ge 2$ for all $0 \le m < t_V$ and $k_{t_V}=1$, plus explicit L11 mismatch indices, certifying $\tau(PV)=t_V$), Type~C3 (L11b(1)+L8(a)), or Type~C4 (L11b(1)--(2)+L9), then $\tau(S_0) \le B(n) := \max_{V \in \mathrm{Leaves}(\mathcal{T})} b(V)$ for all $S_0 \in \{2,3\}^n$, and an attaining witness with $\tau(S^*)=B(n)$ certifies $\max_{S_0 \in \{2,3\}^n} \tau(S_0) = B(n)$.
\end{itemize}

\subsection*{Unproved Obligations (L12a--L12c)}
(1) \textbf{Clause~A (L12a, unproved):} Universal termination for residual seeds with $r_0(S_0) > \lfloor(n-1)/2\rfloor$ (both $33$-free and $33$-containing) remains open; $S_0 = 23222323$ ($n=8, r_0=5$) produces $(c_0,\dots,c_4)=(2,2,2,3,2)$ with a new $222$ at index $11 = 2r_0+1$, showing that L8's criteria do not cover the residual class.
(2) \textbf{Clause~B1 (L12b, unproved):} Certified L11c suffix trees covering all $1 \le n \le 80$ have not yet been generated and independently verified.
(3) \textbf{Clause~B2 (L12c, unproved):} Primary-source alignment with OEIS~A094004 and Chaffin--Linderman--Sloane--Wilks (2013) (convention, offset, reported values, and historical pruning assumptions for $n \ge 49$) and L11c(3) exact-maximum certificates remain pending.

## Known limitations

- Clause A of the original statement (universal termination for all seeds in {2,3}^n) remains unproved for the residual class r_0(S_0) > floor((n-1)/2), which includes both 33-free and 33-containing seeds.
- Clause B1 (certified explicit all-seed upper bounds B(n) for every 1 <= n <= 80) remains unproved: while repaired Lemma L11c gives the exact mathematical certification theorem, executing and independently verifying the certificate trees through n = 80 requires a dedicated computational run.
- Clause B2 (exact maxima Omega(n) aligned with OEIS A094004 and Chaffin-Linderman-Sloane-Wilks 2013, replacing historical pruning assumptions for n >= 49) remains unproved pending both primary-source audit and L11c(3) exact-maximum certification.
- Only the proved partial theorems (L1-L10, L11, L11b, L11c) are claimed as proved; Clauses A, B1, and B2 are explicitly labeled unproved.