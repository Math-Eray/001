# Proof

Evidence for the main statement: FORMALLY_VERIFIED — The Lean 4 kernel accepted a proof of the locked formal statement with only the trusted axioms.; AI_REVIEWED — An AI referee in an isolated context found no remaining error. Not a proof; models can be wrong.; EMPIRICALLY_SUPPORTED — Computations agree on the tested cases only. Not a proof.; HUMAN_REVIEWED — A person approved the result in MathLab..

> Status labels are produced from MathLab's evidence ledger. A reviewed proof is not a machine-checked proof unless marked FORMALLY_VERIFIED.

\textbf{Theorem.}
For every integer $x \ge 1$, let
\[
p_2(x, y, z) = x(4yz - z - 1) - yz, \qquad a(x) = 4p_2(x, 120, 89) + 1 = 170520x - 42719.
\]
Then $a(x) \equiv 121 \pmod{840}$, and the integers $b_2(x, 120, 89), c_2(x, 120, 89), d_2(x, 120, 89)$ given by Ghermoul's explicit solution for the $p_2$ family (arXiv:2508.07383v1, Section~3.2, Case~2, eqs.~(26)--(29)), namely
\begin{align*}
b_2(x, 120, 89) &= 89(479x - 120) = 42631x - 10680, \\
c_2(x, 120, 89) &= 42630(479x - 120)(170520x - 42719), \\
d_2(x, 120, 89) &= 42630 \cdot 89(479x - 120) = 1817359530x - 455288400,
\end{align*}
are pairwise distinct positive integers ($0 < b_2 < d_2 < c_2$) satisfying
\[
\frac{4}{a(x)} = \frac{1}{b_2(x, 120, 89)} + \frac{1}{c_2(x, 120, 89)} + \frac{1}{d_2(x, 120, 89)},
\]
or equivalently in cleared-denominator integer form, $4 b_2 c_2 d_2 = a(x)(c_2 d_2 + b_2 d_2 + b_2 c_2)$.

\medskip
\noindent\textbf{Proof.}
Set $A(x, y) = 4xy - x - y$, $B(y, z) = 4yz - z - 1 = (4y - 1)z - 1$, and $a(x, y, z) = 4p_2(x, y, z) + 1$.

\emph{Step 1 (Algebraic identities; proved).}
Expanding both expressions gives
\[
p_2(x, y, z) = 4xyz - xz - yz - x = z(4xy - x - y) - x = zA - x,
\]
so $a = 4p_2 + 1 = 4zA - (4x - 1)$. Moreover, $(4x - 1)(4y - 1) - 1 = 16xy - 4x - 4y = 4A$, whence
\[
(4y - 1)a + 1 = 4z(4y - 1)A - \bigl((4x - 1)(4y - 1) - 1\bigr) = 4z(4y - 1)A - 4A = 4A(4yz - z - 1) = 4AB.
\]

\emph{Step 2 (Positivity, ordering, and Erd\H{o}s--Straus identity; proved).}
For all integers $x, y, z \ge 1$,
\begin{align*}
A &= 2xy + x(y - 1) + y(x - 1) \ge 2, \\
B &= 2yz + (2y - 1)z - 1 \ge 2, \\
p_2 &= xB - yz = (x - 1)B + yz + (2y - 1)z - 1 \ge 1,
\end{align*}
so $a = 4p_2 + 1 \ge 5$. Furthermore,
\[
a - z = 4xB - 4yz - z + 1 = (4x - 1)B - 2z \ge 3(3z - 1) - 2z = 7z - 3 \ge 4 > 0,
\]
so $a > z$. Since $z \ge 1$, $A \ge 2$, $B \ge 2$, and $a > z$, the integers $b = zA$, $c = zAB$, and $d = aAB$ satisfy $0 < b < c < d$. Using $B + 1 = 4yz - z = z(4y - 1)$ and Step 1,
\[
\frac{1}{b} + \frac{1}{c} + \frac{1}{d} = \frac{B + 1}{zAB} + \frac{1}{aAB} = \frac{4y - 1}{AB} + \frac{1}{aAB} = \frac{(4y - 1)a + 1}{aAB} = \frac{4AB}{aAB} = \frac{4}{a}.
\]

\emph{Step 3 (Uniqueness of the Type I split for $k = 4y - 1$; proved).}
If $b, c \in \mathbb{Z}[x, y, z] \setminus \{0\}$ satisfy $1/b + 1/c = (4y - 1)/(AB)$, then $D = (4y - 1)b - AB$ divides $A^2 B^2$ in the UFD $\mathbb{Z}[x, y, z]$. Since $A = (4y - 1)x - y$ and $B = (4y - 1)z - 1$ are primitive non-associate irreducibles, $D = \varepsilon A^i B^j$ with $\varepsilon \in \{\pm 1\}$ and $i, j \in \{0, 1, 2\}$. Evaluating $AB + D \equiv 0 \pmod{4y - 1}$ at $y = 1/4$ (where $A = -1/4$ and $B = -1$) gives $\varepsilon (-1/4)^i (-1)^j = -1/4$, forcing $i = 1$ and $\varepsilon (-1)^j = 1$. Discarding $D = -AB$ (which gives $b = 0$) leaves $D = A$ and $D = AB^2$, yielding uniquely $\{b, c\} = \{zA, zAB\}$.

\emph{Step 4 (Specialization to $(y, z) = (120, 89)$ and congruence mod $840$; proved).}
At $(y, z) = (120, 89)$ we compute $yz = 10680$, $B(120, 89) = 42720 - 90 = 42630$, $A(x, 120) = 479x - 120$, $p_2(x, 120, 89) = 42630x - 10680$, and
\[
a(x) = 4(42630x - 10680) + 1 = 170520x - 42719 = 840(203x - 51) + 121 \equiv 121 \pmod{840}.
\]
For $x \ge 1$, $A(x, 120) = 479x - 120 \ge 359 > 0$ and $a(x) \ge 127801 > 0$.

\emph{Step 5 (Exact match with Ghermoul's $p_2$ formulas in arXiv:2508.07383v1; cited and proved).}
In arXiv:2508.07383v1, Section~3.1 eqs.~(9)--(12) and Section~3.2 Case~2 eqs.~(26)--(29) (cited), Ghermoul defines $p_2(x, y, z) = (y(4x - 1) - x)z - x = x(4yz - z - 1) - yz$ for all integers $x, y, z \ge 1$ with no additional side conditions, writes $4p_2 + 1 = (4x - 1)(4yz - 1) - 4xz = a(x, y, z)$, and gives the explicit denominators
\begin{align*}
b_2(x, y, z) &= z(4xy - x - y) = zA, \\
c_2(x, y, z) &= (4xy - x - y)((4y - 1)z - 1)((4x - 1)(4yz - 1) - 4xz) = aAB, \\
d_2(x, y, z) &= z(4xy - x - y)((4y - 1)z - 1) = zAB.
\end{align*}
Thus $(b_2, c_2, d_2) = (b, d, c)$ identically in $\mathbb{Z}[x, y, z]$. Evaluating at $(y, z) = (120, 89)$ yields $b_2(x, 120, 89) = 89(479x - 120)$, $c_2(x, 120, 89) = 42630(479x - 120)(170520x - 42719)$, and $d_2(x, 120, 89) = 89 \cdot 42630(479x - 120)$, which are pairwise distinct positive integers ($0 < b_2 < d_2 < c_2$) satisfying $4/a(x) = 1/b_2 + 1/c_2 + 1/d_2$ for every integer $x \ge 1$.

\emph{Step 6 (Verbatim Lean 4 statement-lock formalization; proved).}
The locked Lean~4 definitions and theorem statement are reproduced verbatim below, followed directly by \texttt{:= by} and a complete proof in Lean~4 core:
\begin{verbatim}
def mathlab_p2 (x y z : Int) : Int :=
  x * (4 * y * z - z - 1) - y * z

def mathlab_p2_a (x : Int) : Int :=
  4 * mathlab_p2 x 120 89 + 1

def mathlab_p2_factor (x : Int) : Int :=
  4 * x * 120 - x - 120

def mathlab_p2_coefficient : Int :=
  (4 * 120 - 1) * 89 - 1

theorem mathlab_main (x : Int) (hx : 1 ≤ x) :
    mathlab_p2_a x = 170520 * x - 42719 ∧
    mathlab_p2_a x % 840 = 121 ∧
    (∃ b c d : Int,
      b = 89 * mathlab_p2_factor x ∧
      c = mathlab_p2_factor x * mathlab_p2_coefficient * mathlab_p2_a x ∧
      d = 89 * mathlab_p2_factor x * mathlab_p2_coefficient ∧
      0 < b ∧ 0 < c ∧ 0 < d ∧
      4 * b * c * d = mathlab_p2_a x * (c * d + b * d + b * c)) := by
  have ha : mathlab_p2_a x = 170520 * x - 42719 := by
    unfold mathlab_p2_a mathlab_p2
    omega
  have hmod : mathlab_p2_a x % 840 = 121 := by
    rw [ha]
    omega
  have hf : mathlab_p2_factor x = 479 * x - 120 := by
    unfold mathlab_p2_factor
    omega
  have hk : mathlab_p2_coefficient = 42630 := by
    unfold mathlab_p2_coefficient
    omega
  have ha_pos : 0 < mathlab_p2_a x := by omega
  have hf_pos : 0 < mathlab_p2_factor x := by omega
  have hk_pos : 0 < mathlab_p2_coefficient := by omega
  refine ⟨ha, hmod, 89 * mathlab_p2_factor x, mathlab_p2_factor x * mathlab_p2_coefficient * mathlab_p2_a x, 89 * mathlab_p2_factor x * mathlab_p2_coefficient, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · omega
  · exact Int.mul_pos (Int.mul_pos hf_pos hk_pos) ha_pos
  · exact Int.mul_pos (Int.mul_pos (by decide : (0 : Int) < 89) hf_pos) hk_pos
  · have hlin : 479 * mathlab_p2_a x + 1 = 4 * mathlab_p2_coefficient * mathlab_p2_factor x := by
      rw [ha, hf, hk]
      omega
    have hsum : mathlab_p2_coefficient * mathlab_p2_a x + 89 + mathlab_p2_a x = 89 * (479 * mathlab_p2_a x + 1) := by
      rw [hk]
      omega
    generalize mathlab_p2_factor x = f at hlin ⊢
    generalize mathlab_p2_coefficient = k at hlin hsum ⊢
    generalize mathlab_p2_a x = a at hlin hsum ⊢
    have h1 : f * k * a * (89 * f * k) = (89 * f * f * k) * (k * a) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have h2 : 89 * f * (89 * f * k) = (89 * f * f * k) * 89 := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have h3 : 89 * f * (f * k * a) = (89 * f * f * k) * a := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [h1, h2, h3, ← Int.mul_add, ← Int.mul_add, hsum, hlin]
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
\end{verbatim}
\hfill$\square$

## Known limitations

- Lemma L3 establishes uniqueness of the polynomial split {b, c} only for the Type I multiplier k = 4y - 1 (d = aAB); it does not rule out hypothetical higher-degree polynomial identities arising from other multipliers k in Z[x, y, z].
- As noted in the problem setup, the proved result covers a single linear subprogression 170520x - 42719 inside 121 (mod 840) and makes no claim about primality of a(x) or about covering the entire residue class 121 (mod 840).
- The bibliographic verification of Ghermoul's printed formulas (Lemma L5) relies on the researcher-supplied HTML excerpt of arXiv:2508.07383v1 (Section 3.1 eqs. (9)–(12) and Section 3.2 Case 2 eqs. (26)–(29)).