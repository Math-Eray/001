# Proof

Evidence for the main statement: UNVERIFIED — No evidence beyond a model's claim.; EMPIRICALLY_SUPPORTED — Computations agree on the tested cases only. Not a proof.; PARTIAL_RESULT — Only part of the statement (or a weaker statement) was established..

> Status labels are produced from MathLab's evidence ledger. A reviewed proof is not a machine-checked proof unless marked FORMALLY_VERIFIED.

\section{Definitions, Assumptions, and Search Primitives}
\label{sec:defs}

We work under Assumptions~A1--A5. Every starting sequence $S_0 = (a_1,\dots,a_n) \in \{2,3\}^n$ is finite and nonempty ($n \in \mathbb{Z}_{\ge 1}$). For any finite nonempty integer sequence $S$, its \emph{curling number} is
\[
\operatorname{cn}(S) = \max\{k \in \mathbb{Z}_{\ge 1} : \exists X \in \mathbb{Z}^*,\; Y \in \mathbb{Z}^+ \text{ with } S = X Y^k\},
\]
where $X$ may be empty. Define iterates $c_m(S_0) = \operatorname{cn}(S_m)$ and $S_{m+1} = S_m \cdot c_m(S_0)$ for $m \ge 0$ (concatenation of a single positive integer), writing $S_m = (a_1,\dots,a_{n+m})$. Under our internal stopping convention~A3, define
\[
\tau(S_0) = \inf\{t \in \mathbb{Z}_{\ge 0} : \operatorname{cn}(S_t) = 1\} \in \mathbb{Z}_{\ge 0} \cup \{\infty\},
\]
and, whenever $\tau(S_0) < \infty$ for all $S_0 \in \{2,3\}^n$, set $\Omega_\tau(n) = \max\{\tau(S_0) : S_0 \in \{2,3\}^n\}$. Because OEIS~A094004 and Chaffin--Linderman--Sloane--Wilks (2013) are not directly audited here, we make no claim of convention equivalence, index offset, or replacement of prior pruning assumptions for $n \ge 49$.

For a finite word $W = (w_1,\dots,w_L)$, define the overlapping pair count
\[
\#_{22}(W) = |\{i \in \{1,\dots,L-1\} : w_i = 2 \text{ and } w_{i+1} = 2\}|.
\]
For an infinite word $A = (a_1,a_2,\dots) \in \{2,3\}^\omega$ and $M \ge 1$, set $N_3(M) = |\{1 \le i \le M : a_i = 3\}|$.

Given $S_0 \in \{2,3\}^n$ and $B \in \mathbb{Z}_{\ge 0}$, the bounded finite test $\operatorname{Exceeds}(S_0, B)$ initializes $W_0 := S_0$ and for $j = 0,1,\dots,B$ computes $c_j := \operatorname{cn}(W_j)$ by checking all periods $1 \le p \le \lfloor |W_j|/2\rfloor$; if $c_j = 1$ it immediately returns $\mathsf{FALSE}$, otherwise it sets $W_{j+1} := W_j \cdot c_j$. If $c_j \ge 2$ for all $0 \le j \le B$, it returns $\mathsf{TRUE}$. Thus $\operatorname{Exceeds}(S_0,B)$ halts in at most $B+1$ evaluations of $\operatorname{cn}$ and returns $\mathsf{TRUE}$ iff $\tau(S_0) > B$.

A finite word $W = (W_1,\dots,W_{|W|})$ has \emph{period} $p \in \mathbb{Z}_{\ge 1}$ iff $W_i = W_{i+p}$ for all $1 \le i \le |W|-p$ (allowing an empty index range, so every $p \ge |W|$ is vacuously a period). For $1 \le d \le n$ and $U \in \{2,3\}^d$ with $t = \tau(U) < \infty$ and iterates $U_0,\dots,U_t$ ($u_m = \operatorname{cn}(U_m)$), the \emph{static obstruction set} $\operatorname{Obs}_n(U)$ is the union of: (i) all $(m,p)$ with $0 \le m < t$, $u_m = 2$, $\lfloor (d+m)/3\rfloor < p \le \lfloor (n+m)/3\rfloor$, such that $U_m$ has period $p$; and (ii) if $t = 0$ or ($t \ge 1$ and $u_{t-1} \in \{2,3\}$), all $(t,p)$ with $\lfloor (d+t)/2\rfloor < p \le \lfloor (n+t)/2\rfloor$ such that $U_t$ has period $p$.

We now formally define all search primitives used in Lemma~10 (addressing \texttt{iss\_f61ffea5c90944fe}). Fix $n \in \mathbb{Z}_{\ge 1}$ and $B \in \mathbb{Z}_{\ge 0}$.
\begin{itemize}
\item \textbf{Consistent partial seed state:} A pair $\sigma = (\alpha, E)$ where $E$ is an equivalence relation on $\{1,\dots,n\}$ and $\alpha : \{1,\dots,n\} \to \{2,3,?\}$ satisfies the \emph{classwise assignment invariant}: $\alpha(i) = \alpha(j)$ for all $(i,j) \in E$.
\item \textbf{Free classes, $f(\sigma)$, class assignment, and root:} An $E$-class $C \in \{1,\dots,n\}/E$ is \emph{free} if $\alpha(i) = ?$ for all (equivalently, any) $i \in C$, and \emph{assigned} if $\alpha(i) \in \{2,3\}$ for all $i \in C$. In particular, if $\alpha(i) = ?$ for some $i$, then its entire class $[i]_E$ is free. Let $f(\sigma) \in \{0,\dots,n\}$ denote the number of free $E$-classes. For a free $E$-class $r$ and $c \in \{2,3\}$, define $\sigma[r := c] = (\alpha_c, E)$ by $\alpha_c(i) = c$ for $i \in r$ and $\alpha_c(i) = \alpha(i)$ for $i \notin r$; this is consistent with $f(\sigma[r:=c]) = f(\sigma) - 1$. The \emph{root state} is $\sigma_0 = (\alpha_0, E_0)$ with $\alpha_0 \equiv ?$ and $E_0 = \{(i,i) : 1 \le i \le n\}$, having $f(\sigma_0) = n$.
\item \textbf{Satisfaction and trajectory invariant:} A concrete seed $S_0 = (a_1,\dots,a_n) \in \{2,3\}^n$ \emph{satisfies} $\sigma$ (written $S_0 \models \sigma$) iff (1) $\alpha(i) \in \{2,3\} \implies a_i = \alpha(i)$ for all $i$, and (2) $(i,j) \in E \implies a_i = a_j$. Every consistent $\sigma$ has exactly $2^{f(\sigma)} \ge 1$ completions $S_0 \models \sigma$, and every $S_0 \in \{2,3\}^n$ satisfies $\sigma_0$. For $m \in \{0,\dots,B\}$ and $T = (t_1,\dots,t_m) \in \{2,3\}^m$, define the \emph{trajectory invariant} $I(\sigma, T; S_0)$ to hold iff $S_0 \models \sigma$ and $(c_0(S_0),\dots,c_{m-1}(S_0)) = T$ (second conjunct vacuous for $m=0, T=\varepsilon$). Note $I(\sigma, T; S_0)$ implies $S_m(S_0) = S_0 \cdot T$ and $m \le \tau(S_0)$, and $I(\sigma_0, \varepsilon; S_0)$ holds for all $S_0 \in \{2,3\}^n$.
\item \textbf{Extended valuation and power equations:} Set $L = n+m$ and define $\operatorname{val}_{\sigma,T} : \{1,\dots,L\} \to \{2,3,?\}$ by $\operatorname{val}_{\sigma,T}(i) = \alpha(i)$ for $1 \le i \le n$ and $\operatorname{val}_{\sigma,T}(i) = t_{i-n}$ for $n < i \le L$. For $k \in \{2,3,4\}$ and $p \in \{1,\dots,\lfloor L/k\rfloor\}$, define $\operatorname{Req}(L,p,k) = \{(i-p, i) : L-(k-1)p+1 \le i \le L\}$. A word $w \in \{2,3\}^L$ ends in a $k$-th power of period $p$ iff $w_u = w_v$ for all $(u,v) \in \operatorname{Req}(L,p,k)$.
\item \textbf{Guaranteed-power test and lower bound:} $\operatorname{GuaranteedPower}(\sigma,T,p,k)$ holds iff for every $(u,v) \in \operatorname{Req}(L,p,k)$, either $\operatorname{val}_{\sigma,T}(u) = \operatorname{val}_{\sigma,T}(v) \in \{2,3\}$ or ($u,v \in \{1,\dots,n\}$ and $(u,v) \in E$). Define
\[
k_{\min}(\sigma,T) = \max\bigl(\{1\} \cup \{k \in \{2,3,4\} : \exists p \in \{1,\dots,\lfloor L/k\rfloor\},\; \operatorname{GuaranteedPower}(\sigma,T,p,k)\}\bigr) \in \{1,2,3,4\}.
\]
\item \textbf{Projection, successor sets, and empty disjunction:} For $k \in \{2,3,4\}$ and $p \in \{1,\dots,\lfloor L/k\rfloor\}$, let $\sim$ be the equivalence relation on $\{1,\dots,L\}$ generated by $E \cup \operatorname{Req}(L,p,k)$, and for each $\sim$-class $K$ set $\operatorname{Vals}(K) = \{\operatorname{val}_{\sigma,T}(i) : i \in K,\; \operatorname{val}_{\sigma,T}(i) \in \{2,3\}\}$. If $|\operatorname{Vals}(K)| = 2$ for some $K$, set $\operatorname{ForcePower}(\sigma,T,p,k) = \bot$. Otherwise define $\operatorname{ForcePower}(\sigma,T,p,k) = (\alpha', E')$ on $\{1,\dots,n\}$ by $E' = (\sim) \cap \{1,\dots,n\}^2$, $\alpha'(i) = c$ if $\operatorname{Vals}([i]_\sim) = \{c\}$, and $\alpha'(i) = ?$ if $\operatorname{Vals}([i]_\sim) = \emptyset$. For $k \in \{2,3\}$, set $P_k(\sigma,T) = \{\operatorname{ForcePower}(\sigma,T,p,k) : 1 \le p \le \lfloor L/k\rfloor\} \setminus \{\bot\}$. We adopt the standard empty-disjunction convention $\bigvee_{x \in \emptyset} \Phi(x) \equiv \mathsf{FALSE}$.
\end{itemize}

\section{Firewalls and Separate Weaker Theorem (Lemmas L1--L7)}

\noindent\textbf{Lemma L1 (Alphabet Closure and Instant Termination on $\ge 4$).} If $S_m \in \{2,3\}^{n+m}$ and $c_m \ge 4$, then $c_{m+1} = 1$, because $c_m$ occurs uniquely at the final index of $S_{m+1}$, preventing any suffix square $Y^2$. Hence $m \le \tau(S_0) \implies \tau(S_0) = m+1$, and by induction $S_m \in \{2,3\}^{n+m}$ for all $0 \le m < \tau(S_0)$ and $c_m \in \{2,3\}$ for all $0 \le m < \tau(S_0)-1$. \hfill$\square$

\noindent\textbf{Lemma L2 (Cube-of-3 Termination).} If $m \le \tau(S_0)$, $S_m \in \{2,3\}^{n+m}$, and $S_m$ ends in $333$, then $c_m \ge 3$: $c_m \ge 4$ gives $\tau(S_0) = m+1$ (L1), and $c_m = 3$ yields $3^4$ at step $m+1$, giving $\tau(S_0) = m+2$ (L1). \hfill$\square$

\noindent\textbf{Lemma L3 (Sole-222-Suffix Termination).} If $m \le \tau(S_0)$ and $S_m \in \{2,3\}^{n+m}$ has a sole occurrence of $222$ located as its suffix, then either $c_m \ge 4$ ($\tau = m+1$) or $c_m = 3$ and $S_{m+1}$ ends in $2223$, which has no suffix square of period $p \in \{1,2,3\}$ (direct mismatch) nor $p \ge 4$ (would force an earlier $222$), so $c_{m+1} = 1$ and $\tau(S_0) = m+1$. \hfill$\square$

\noindent\textbf{Lemma L4 (At-Most-One-22 New-Pair Termination).} If $m \le \tau(S_0)$, $S_m \in \{2,3\}^{n+m}$ has $\#_{22}(S_m) \le 1$, ends in $2$ but not $22$, and $c_m = 2$, then $S_{m+1}$ has no $222$, ends in $22$, and has $\#_{22}(S_{m+1}) \le 2$. Thus $c_{m+1} = 2$ (else a suffix $Y^k$, $k \ge 3$, forces $222$ for $|Y|=1$ or $\#_{22} \ge 3$ for $|Y| \ge 2$), so $S_{m+2}$ has a sole $222$ at its suffix, and L3 gives $\tau(S_0) = m+3$. \hfill$\square$

\noindent\textbf{Lemma L5 (Sole-33-Suffix Termination).} If $m \le \tau(S_0)$ and $S_m \in \{2,3\}^{n+m}$ has a sole occurrence of $33$ as its suffix, then $c_m \ge 4$ gives $\tau = m+1$, $c_m = 3$ gives $\tau \le m+3$ (L2), and $c_m = 2$ yields $S_{m+1}$ ending in $332$ with no suffix square ($p=1,2$ mismatch; $p \ge 3$ forces an earlier $33$), so $\tau(S_0) = m+1 \le m+3$. \hfill$\square$

\noindent\textbf{Lemma L6 (Forced $332$-Block).} Under the hypotheses of L4 (without fixing $c_m$), either $\tau(S_0) \le m+5$ or $m+3 \le \tau(S_0)$ and $S_{m+3} = S_m \cdot 332$ (preserving $\#_{22} \le 1$ and ending in $2$ but not $22$). Indeed, $c_m \in \{1,2\}$ or $c_m \ge 4$ terminate within $m+3$ steps (L1, L4); if $c_m = 3$, then $S_m$ ends in $Y^3$ with $|Y| \ge 2$, $Y$ ending in $2$, and $Y$ starting with $3$ (else two $22$ boundaries contradict $\#_{22}(S_m) \le 1$), so $S_{m+1}$ ends in $3(U3)^3$, forcing $c_{m+1} \ge 3$. If $c_{m+1} = 3$, $S_{m+2}$ ends in $233$, so $c_{m+2} \ge 2$, leaving $c_{m+2} = 2$ as the only branch not terminating by $m+5$. \hfill$\square$

\noindent\textbf{Theorem L7 (Separate Weaker Theorem).} For every $n \ge 1$ and every $S_0 \in \{2,3\}^n$ with $\#_{22}(S_0) \le 1$, we have $\tau(S_0) \le 13$.
\emph{Proof.} Case analysis on the suffix of $S_0$ ($22$, $2$ not $22$, $333$, $33$ not $333$, or $3$ not $33$) either terminates with $\tau(S_0) \le 4$ or reaches $S_r$ ($r \in \{0,1,2\}$) satisfying the hypotheses of L6 (with $S_2$ ending in $2332$ when $r=2$). Iterating L6 three times for $r \in \{0,1\}$ (twice for $r=2$) either exits early with $\tau \le 12$ or produces a suffix $2(332)^3$, which forces two $3$-appends (or earlier termination) reaching $(233)^4$ and terminating by L1 at $\tau(S_0) \le r+12 \le 13$ (for $r \in \{0,1\}$) or $\tau(S_0) \le 11$ (for $r=2$). \hfill$\square$

\section{Necessary Conditions on Hypothetical Counterexamples (Lemma L8)}

\noindent\textbf{Lemma L8.} If $S_0 \in \{2,3\}^n$ has $\tau(S_0) = \infty$ with infinite trajectory $A = (a_1,a_2,\dots) \in \{2,3\}^\omega$, then: (i) every prefix $a_1\cdots a_m$ ($m \ge n$) has $a_{m+1} \in \{2,3\}$ and no $4$th-power suffix (L1); (ii) $A$ is not eventually periodic (else $u v^q$ with $q \ge 4$ and $|u|+q|v| \ge n$ ends in $v^4$); (iii) no prefix $a_1\cdots a_m$ ($m \ge n$) ends in $333$ (L2), every $33$ ending at $m \ge n$ is followed by $2$, and every $222$ ending at $m \ge n$ is followed by $3$; (iv) every $4$-block in $(a_{n+1},\dots)$ has at least one $3$ and every $3$-block has at most two $3$s, giving $1/4 \le \liminf_{M\to\infty} N_3(M)/M \le \limsup_{M\to\infty} N_3(M)/M \le 2/3$; (v) $\#_{22}(S_0) \ge 2$ (L7). \hfill$\square$

\section{Static Suffix Pruning via $\operatorname{Obs}_n(U)$ (Lemma L9)}

\noindent\textbf{Lemma L9.} Fix $1 \le d \le n$ and $U \in \{2,3\}^d$ with $t = \tau(U) < \infty$. (a) If $\operatorname{Obs}_n(U) = \emptyset$, then $\tau(X \cdot U) \le t$ for every $X \in \{2,3\}^{n-d}$. Indeed, if $c_m = u_m$ for all $0 \le m \le t$ then $\tau(X \cdot U) = t$; otherwise at the minimal $m \le t$ with $c_m > u_m$, the cases $u_m \ge 4$ and $u_m = 3$ terminate within $t$ steps by L1, while $u_m = 2, c_m = 3$ and $u_m = 1$ (with $t=0$ or $u_{t-1} \in \{2,3\}$) produce a period $p$ placing $(m,p)$ or $(t,p)$ in $\operatorname{Obs}_n(U)$, contradiction. (b) Consequently, $(\operatorname{Obs}_n(U) = \emptyset \land \tau(U) \le M)$ is sufficient (not necessary, as shown by $n=2, U=2, M=2$) to prune the subtree of $U$ safely. (c) If $d \le \lfloor (n-t)/2\rfloor$ and ($t=0$ or $u_{t-1} \in \{2,3\}$), then $(t, \lfloor(n+t)/2\rfloor) \in \operatorname{Obs}_n(U)$; if $0 \le m < t$, $u_m = 2$, and $d \le \lfloor (n-2m)/3\rfloor$, then $(m, \lfloor(n+m)/3\rfloor) \in \operatorname{Obs}_n(U)$ (sufficient, not necessary, e.g. $n=4, U=232$). \hfill$\square$

\section{Partial-State Period-Branching Search (Lemma L10)}

Using the search primitives defined in Section~\ref{sec:defs}, fix $n \ge 1$, $B \ge 0$, and $f_0 \ge 0$, and define $\operatorname{Search}(\sigma, T, B, f_0)$ for consistent $\sigma = (\alpha, E)$ on $\{1,\dots,n\}$ and $T \in \{2,3\}^m$ ($0 \le m \le B$):
\begin{enumerate}
\item If $f(\sigma) \le f_0$, return $\bigvee_{S_0 \models \sigma} \operatorname{Exceeds}(S_0, B)$.
\item If $m = B$ and $f(\sigma) > f_0$: if $k_{\min}(\sigma, T) = 1$ and $P_2(\sigma, T) = \emptyset$, return $\mathsf{FALSE}$; otherwise let $r = [i]_E$ for the least $i$ with $\alpha(i) = ?$ (wholly free by the classwise assignment invariant), and return $\operatorname{Search}(\sigma[r:=2], T, B, f_0) \lor \operatorname{Search}(\sigma[r:=3], T, B, f_0)$.
\item If $m < B$ and $f(\sigma) > f_0$: let $k_m = k_{\min}(\sigma, T)$. If $k_m = 4$, return $\mathsf{FALSE}$; if $k_m = 3$, return $\bigvee_{\sigma' \in P_3(\sigma, T)} \operatorname{Search}(\sigma', T\cdot 3, B, f_0)$; if $k_m \in \{1,2\}$, return $\bigl(\bigvee_{\sigma' \in P_2(\sigma, T)} \operatorname{Search}(\sigma', T\cdot 2, B, f_0)\bigr) \lor \bigl(\bigvee_{\sigma' \in P_3(\sigma, T)} \operatorname{Search}(\sigma', T\cdot 3, B, f_0)\bigr)$.
\end{enumerate}

\noindent\textbf{Theorem L10.} (1) \emph{Exactness of $\operatorname{ForcePower}$:} For all consistent $\sigma$, $T \in \{2,3\}^m$, $k \in \{2,3,4\}$, and $1 \le p \le \lfloor(n+m)/k\rfloor$, if $\operatorname{ForcePower}(\sigma,T,p,k) = \bot$ then no $S_0 \models \sigma$ makes $S_0 \cdot T$ end in a $k$-th power of period $p$; if it returns $\sigma' \ne \bot$, then $\sigma'$ is consistent and $S_0 \models \sigma' \iff (S_0 \models \sigma \land S_0\cdot T \text{ ends in a } k\text{-th power of period } p)$.
(2) \emph{Soundness of $k_{\min}$:} $S_0 \models \sigma \implies \operatorname{cn}(S_0 \cdot T) \ge k_{\min}(\sigma, T)$.
(3) \emph{Termination:} $\operatorname{Search}(\sigma, T, B, f_0)$ halts in finitely many steps by well-founded lexicographic induction on $\mu(\sigma, T) = (B - |T|, f(\sigma)) \in \mathbb{Z}_{\ge 0}^2$.
(4) \emph{Completeness:} $(\exists S_0 \in \{2,3\}^n,\; I(\sigma, T; S_0) \land \tau(S_0) > B) \implies \operatorname{Search}(\sigma, T, B, f_0) = \mathsf{TRUE}$.
(5) \emph{Soundness:} $\operatorname{Search}(\sigma, T, B, f_0) = \mathsf{TRUE} \implies (\exists S_0 \in \{2,3\}^n,\; S_0 \models \sigma \land \tau(S_0) > B)$.
(6) \emph{Root Equivalence:} $\operatorname{Search}(\sigma_0, \varepsilon, B, f_0) = \mathsf{FALSE} \iff \forall S_0 \in \{2,3\}^n,\; \tau(S_0) \le B$.
\emph{Proof.} Full proofs of (1)--(6) are given verbatim in Lemma~L10 of the structured artifact; in particular, soundness (5) uses the empty-disjunction convention, (1)(b) ($S_0 \models \sigma' \implies S_0 \models \sigma$), and the fact that $m = B$ branches on $\sigma[r:=2], \sigma[r:=3]$ down to the exact base case $f(\sigma) \le f_0$. \hfill$\square$

\section{Hand Verification (Lemma L11), Repaired Verification Script, and Open Obligations}

\noindent\textbf{Lemma L11.} By direct evaluation of all $2+4+8=14$ seeds, $\Omega_\tau(1) = 0$ (witnesses $2,3$), $\Omega_\tau(2) = 2$ (unique witness $22$), and $\Omega_\tau(3) = 2$ (witnesses $322, 333$). \hfill$\square$

To repair \texttt{iss\_e5a778f6a33a4b0e}, the Python implementation of Lemma~L10 below defines a total-order key \texttt{state\_sort\_key} mapping \texttt{None} to \texttt{0} in \texttt{P\_k}, preventing any \texttt{TypeError} when two successor states share a parent tuple. It separates exhaustive enumeration ($n = 1\dots 12$), the explicit regression check at $(n=5, B=4, f_0=2)$, and L10 cross-checks ($n = 1\dots 7, f_0 = 2$):
\begin{verbatim}
import itertools

def cn(seq):
    L = len(seq)
    best = 1
    for p in range(1, L // 2 + 1):
        k = 1
        while (k + 1) * p <= L and seq[L - (k + 1) * p : L - k * p] == seq[L - p : L]:
            k += 1
        if k > best:
            best = k
    return best

def tau_exact(s0):
    w = list(s0)
    t = 0
    while True:
        c = cn(w)
        if c == 1:
            return t
        w.append(c)
        t += 1

def exceeds(s0, B):
    w = list(s0)
    for _ in range(B + 1):
        c = cn(w)
        if c == 1:
            return False
        w.append(c)
    return True

def state_sort_key(st):
    parent, val = st
    return (parent, tuple(0 if v is None else v for v in val))

def canonicalize(n, uf_parent, class_val):
    def find(x):
        while uf_parent[x] != x:
            uf_parent[x] = uf_parent[uf_parent[x]]
            x = uf_parent[x]
        return x
    rep_min = {}
    for i in range(n):
        r = find(i)
        if r not in rep_min:
            rep_min[r] = i
    parent = tuple(rep_min[find(i)] for i in range(n))
    val = tuple(class_val[find(i)] for i in range(n))
    return (parent, val)

def force_power(sigma, tail, p, k):
    sp, sv = sigma
    n = len(sp)
    L = n + len(tail)
    uf_parent = list(range(L))
    class_val = [None] * L
    for i in range(n):
        uf_parent[i] = sp[i]
        class_val[i] = sv[i]
    for i in range(n, L):
        class_val[i] = tail[i - n]

    def find(x):
        while uf_parent[x] != x:
            uf_parent[x] = uf_parent[uf_parent[x]]
            x = uf_parent[x]
        return x

    def union(a, b):
        ra, rb = find(a), find(b)
        if ra == rb:
            return True
        va, vb = class_val[ra], class_val[rb]
        if va is not None and vb is not None and va != vb:
            return False
        merged = va if va is not None else vb
        if ra < rb:
            uf_parent[rb] = ra
            class_val[ra] = merged
        else:
            uf_parent[ra] = rb
            class_val[rb] = merged
        return True

    for i in range(L - (k - 1) * p, L):
        if not union(i - p, i):
            return None
    return canonicalize(n, uf_parent, class_val)

def guaranteed_power(sigma, tail, p, k):
    parent, val = sigma
    n = len(parent)
    L = n + len(tail)
    for i in range(L - (k - 1) * p, L):
        u, v = i - p, i
        vu = val[u] if u < n else tail[u - n]
        vv = val[v] if v < n else tail[v - n]
        if vu is not None and vv is not None and vu == vv:
            continue
        if u < n and v < n and parent[u] == parent[v]:
            continue
        return False
    return True

def k_min(sigma, tail):
    n = len(sigma[0])
    L = n + len(tail)
    best = 1
    for k in (2, 3, 4):
        for p in range(1, L // k + 1):
            if guaranteed_power(sigma, tail, p, k):
                best = k
                break
    return best

def P_k(sigma, tail, k):
    n = len(sigma[0])
    L = n + len(tail)
    out = set()
    for p in range(1, L // k + 1):
        st = force_power(sigma, tail, p, k)
        if st is not None:
            out.add(st)
    return sorted(out, key=state_sort_key)

def free_classes(sigma):
    parent, val = sigma
    return [r for r in range(len(parent)) if parent[r] == r and val[r] is None]

def assign_class(sigma, r, c):
    parent, val = sigma
    new_val = tuple(c if parent[i] == r else val[i] for i in range(len(parent)))
    return (parent, new_val)

def search_rec(sigma, tail, B, f0):
    f_list = free_classes(sigma)
    if len(f_list) <= f0:
        def enum_completions(idx, cur_sigma):
            if idx == len(f_list):
                return exceeds(cur_sigma[1], B)
            r = f_list[idx]
            return enum_completions(idx + 1, assign_class(cur_sigma, r, 2)) or \
                   enum_completions(idx + 1, assign_class(cur_sigma, r, 3))
        return enum_completions(0, sigma)

    m = len(tail)
    km = k_min(sigma, tail)
    if m == B:
        if km == 1 and not P_k(sigma, tail, 2):
            return False
        r = f_list[0]
        return search_rec(assign_class(sigma, r, 2), tail, B, f0) or \
               search_rec(assign_class(sigma, r, 3), tail, B, f0)

    if km == 4:
        return False
    if km == 3:
        for st in P_k(sigma, tail, 3):
            if search_rec(st, tail + (3,), B, f0):
                return True
        return False
    for st in P_k(sigma, tail, 2):
        if search_rec(st, tail + (2,), B, f0):
            return True
    for st in P_k(sigma, tail, 3):
        if search_rec(st, tail + (3,), B, f0):
            return True
    return False

def search_root(n, B, f0=2):
    sigma0 = (tuple(range(n)), (None,) * n)
    return search_rec(sigma0, (), B, f0)

print('=== SECTION A: EXHAUSTIVE ENUMERATION (n = 1..12) ===')
omega = {}
for n in range(1, 13):
    best_t = -1
    best_w = None
    for s0 in itertools.product((2, 3), repeat=n):
        t = tau_exact(s0)
        if t > best_t:
            best_t = t
            best_w = s0
    omega[n] = best_t
    print(f'n={n}: Omega_tau={best_t}, witness={"".join(map(str, best_w))}')

print('=== SECTION B: REGRESSION CHECK iss_e5a778f6a33a4b0e (n=5, B=4, f0=2) ===')
reg_search = search_root(5, 4, 2)
reg_exh = any(exceeds(s0, 4) for s0 in itertools.product((2, 3), repeat=5))
assert reg_search == reg_exh, (reg_search, reg_exh)
print(f'n=5, B=4, f0=2: search={reg_search}, exhaustive={reg_exh} -> REGRESSION_CHECK_OK')

print('=== SECTION C: L10 PARTIAL-SEARCH CROSS-CHECK (n = 1..7, f0 = 2) ===')
for n in range(1, 8):
    B_hi = omega[n]
    r_hi = search_root(n, B_hi, 2)
    assert r_hi is False, (n, B_hi, r_hi)
    print(f'n={n}, B={B_hi}: search={r_hi}, expected=False -> OK')
    if B_hi >= 1:
        B_lo = B_hi - 1
        r_lo = search_root(n, B_lo, 2)
        assert r_lo is True, (n, B_lo, r_lo)
        print(f'n={n}, B={B_lo}: search={r_lo}, expected=True -> OK')

print('ALL_ADVERTISED_CHECKS_PASSED')
\end{verbatim}

\noindent\textbf{Remaining Open Obligations.} (1) Full binary termination for $\#_{22}(S_0) \ge 2$ remains unproved (S6, \texttt{iss\_43da5a1c385f415e}). (2) Certified explicit all-seed upper bounds $B(n)$ for $4 \le n \le 80$ remain unproved (S7(1), \texttt{iss\_714669ac1e74424f}). (3) Primary-source auditing of OEIS~A094004 and Chaffin--Linderman--Sloane--Wilks (2013) plus certified maxima replacing prior pruning assumptions for $n \ge 49$ remain unproved (A3, S7(2), \texttt{iss\_7dbb65e194554cfe}).

## Known limitations

- Only a separate weaker theorem (L7: tau(S_0) <= 13 for all S_0 in {2,3}^n with #_{22}(S_0) <= 1) is proved unconditionally across all n >= 1; the full binary Curling Number Conjecture for seeds with #_{22}(S_0) >= 2 remains open (S6, iss_43da5a1c385f415e).
- For the finite fallback (S7(1), iss_714669ac1e74424f), certified all-seed upper bounds B(n) for 4 <= n <= 80 are not yet proved; only n = 1, 2, 3 are proved by hand (L11), and the repaired script in computationsRequested[0].sympy targets exhaustive verification for n <= 12 and L10 cross-checks for n <= 7.
- OEIS A094004 and Chaffin-Linderman-Sloane-Wilks (2013) have not been directly audited (A3, S7(2), iss_7dbb65e194554cfe), so no counting-convention equivalence, index offset, or replacement of prior pruning assumptions for n >= 49 is claimed.