# Proof

Evidence for the main statement: AI_REVIEWED — An AI referee in an isolated context found no remaining error. Not a proof; models can be wrong.; EMPIRICALLY_SUPPORTED — Computations agree on the tested cases only. Not a proof.; HUMAN_REVIEWED — A person approved the result in MathLab.; KNOWN_RESULT — The novelty audit matched it to known literature..

> Status labels are produced from MathLab's evidence ledger. A reviewed proof is not a machine-checked proof unless marked FORMALLY_VERIFIED.

\begin{theorem}
For every sequence $(a_1, a_2, a_3, a_4, a_5) \in \mathbb{R}^5$ of pairwise distinct real numbers, there exist indices $1 \le i < j < k \le 5$ such that either $a_i < a_j < a_k$ or $a_i > a_j > a_k$.
\end{theorem}

\begin{proof}
Fix $(a_1, a_2, a_3, a_4, a_5) \in \mathbb{R}^5$ with $a_u \neq a_v$ whenever $1 \le u < v \le 5$.

\medskip\noindent\textbf{Step 1 (Existence and bounds of endpoint maxima).}
For each $j \in \{1,2,3,4,5\}$, define
\[
\mathcal{L}_j^+ := \bigl\{ m \in \mathbb{Z}_{\ge 1} : \exists\, 1 \le i_1 < \dots < i_m = j \text{ with } a_{i_1} < \dots < a_{i_m} \bigr\},
\]
\[
\mathcal{L}_j^- := \bigl\{ m \in \mathbb{Z}_{\ge 1} : \exists\, 1 \le i_1 < \dots < i_m = j \text{ with } a_{i_1} > \dots > a_{i_m} \bigr\}.
\]
The singleton index tuple $(j)$ vacuously satisfies both monotonicity conditions, so $1 \in \mathcal{L}_j^+$ and $1 \in \mathcal{L}_j^-$; hence both sets are nonempty. Moreover, for any strictly increasing integer tuple $1 \le i_1 < \dots < i_m = j$, induction on $t \in \{1,\dots,m\}$ gives $i_t \ge t$ (since $i_1 \ge 1$ and $i_{t+1} \ge i_t + 1$), whence $m \le i_m = j$. Therefore $\mathcal{L}_j^+, \mathcal{L}_j^- \subseteq \{1, 2, \dots, j\}$. Since every nonempty finite set of positive integers has a maximum, the integers
\[
I_j := \max \mathcal{L}_j^+, \qquad D_j := \max \mathcal{L}_j^-
\]
exist and satisfy $1 \le I_j \le j$ and $1 \le D_j \le j$ for every $j \in \{1,2,3,4,5\}$.

\medskip\noindent\textbf{Step 2 (Injectivity of the endpoint-label map).}
Define $\Phi : \{1,2,3,4,5\} \to \mathbb{Z}_{\ge 1} \times \mathbb{Z}_{\ge 1}$ by $\Phi(j) := (I_j, D_j)$. Let $1 \le i < j \le 5$. Since the terms are pairwise distinct, $a_i \neq a_j$, so by trichotomy of $<$ on $\mathbb{R}$ either $a_i < a_j$ or $a_i > a_j$.
\begin{itemize}
\item If $a_i < a_j$: since $I_i \in \mathcal{L}_i^+$, there exist indices $1 \le i_1 < \dots < i_{I_i} = i$ with $a_{i_1} < \dots < a_{i_{I_i}}$. Appending $j$ yields $1 \le i_1 < \dots < i_{I_i} < j$ and $a_{i_1} < \dots < a_{i_{I_i}} = a_i < a_j$. Thus $I_i + 1 \in \mathcal{L}_j^+$, so $I_j = \max \mathcal{L}_j^+ \ge I_i + 1 > I_i$, whence $\Phi(i) \neq \Phi(j)$.
\item If $a_i > a_j$: since $D_i \in \mathcal{L}_i^-$, there exist indices $1 \le k_1 < \dots < k_{D_i} = i$ with $a_{k_1} > \dots > a_{k_{D_i}}$. Appending $j$ yields $1 \le k_1 < \dots < k_{D_i} < j$ and $a_{k_1} > \dots > a_{k_{D_i}} = a_i > a_j$. Thus $D_i + 1 \in \mathcal{L}_j^-$, so $D_j = \max \mathcal{L}_j^- \ge D_i + 1 > D_i$, whence $\Phi(i) \neq \Phi(j)$.
\end{itemize}
Hence $\Phi$ is injective on $\{1,2,3,4,5\}$.

\medskip\noindent\textbf{Step 3 (Contradiction via the Pigeonhole Principle).}
Suppose for contradiction that there do not exist indices $1 \le i < j < k \le 5$ satisfying $(a_i < a_j < a_k) \lor (a_i > a_j > a_k)$. If $I_r \ge 3$ for some $r \in \{1,2,3,4,5\}$, then taking the first three indices of a witnessing strictly increasing subsequence of length $I_r$ ending at $r$ would produce $1 \le i_1 < i_2 < i_3 \le 5$ with $a_{i_1} < a_{i_2} < a_{i_3}$, contrary to assumption; similarly $D_r \ge 3$ is impossible. Combining this with $I_r, D_r \ge 1$ from Step 1 gives
\[
\Phi(r) = (I_r, D_r) \in \{1,2\} \times \{1,2\} \qquad \text{for all } r \in \{1,2,3,4,5\}.
\]
Thus $\Phi$ maps the $5$-element set $\{1,2,3,4,5\}$ into the $4$-element set $\{1,2\} \times \{1,2\}$. By the Pigeonhole Principle, there exist $1 \le i < j \le 5$ with $\Phi(i) = \Phi(j)$, contradicting Step 2. Consequently, there exist indices $1 \le i < j < k \le 5$ such that $a_i < a_j < a_k$ or $a_i > a_j > a_k$.
\end{proof}

## Known limitations

- This proof establishes specifically the n = 5, length-3 statement frozen in the original research statement; the general Erd\H{o}s--Szekeres theorem for (r-1)(s-1)+1 distinct terms uses the same endpoint-label pigeonhole mechanism on \{1,\dots,r-1\} \times \{1,\dots,s-1\}, but is not formally proved here.
- The length bound 5 is sharp for length-3 monotone subsequences: the 4-term sequence (2, 1, 4, 3) has pairwise distinct terms and contains neither an increasing nor a decreasing subsequence of length 3.