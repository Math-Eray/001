# Proof

Evidence for the main statement: UNVERIFIED — No evidence beyond a model's claim.; EMPIRICALLY_SUPPORTED — Computations agree on the tested cases only. Not a proof.; PARTIAL_RESULT — Only part of the statement (or a weaker statement) was established..

> Status labels are produced from MathLab's evidence ledger. A reviewed proof is not a machine-checked proof unless marked FORMALLY_VERIFIED.

\paragraph{§5(i). Full ordered coverage and classification.} The accepted cycle descriptions follow. Each row gives a representative, least period, allowed witness, least first-entry index for that witness, and its entry pair. The other attained cycles are exactly the singletons \(\{(d,d)\}\) for \(2\leq d\leq9999\), each with its own state as witness, period one, and entry index zero.
\[
\begin{array}{c|r|c|r|c}
 r&\lambda&\text{witness}&\mu&\text{entry}\\\hline
 (13,61)&18&(1,1)&37&(48,13)\\
 (7,31)&136&(1,4)&6&(11,9)\\
 (89,433)&56&(1,36)&25&(119,109)\\
 (17,43)&19&(1,62)&10&(23,27)\\
 (37,199)&11&(1,6946)&41&(37,199)\\
 (127,509)&10&(4,3099)&7&(757,257)
\end{array}
\]
The source of the acceptance pass is the complete executable generator and checker in the supplied candidate's §5(i), retained unchanged. Its replay in this turn returned the following record.
\begin{verbatim}
{"seeds":99980001,"cycleStates":10248,"witnesses":10004,"counts":[46976286,47314027,2238032,3090300,34518,6308,320530],"outside":24999412,"maxHeight":444,"maxReturn":87,"maxSum":3120275,"example":{"mu":444,"period":136,"entry":[19,25],"representative":[7,31]}}
\end{verbatim}
The class counts are in tag order. The seed \((3723,7377)\) attains the maximum height. To recover the exact result for an arbitrary allowed seed after running the verifier, read the label \(z\) at its slot, set \(\mu=\lfloor z/8\rfloor\) and \(c=z\bmod8\), and take \(P_\mu=T^\mu(a,b)\). For \(1\leq c\leq6\), use row \(c\) for \((r,\lambda)\). For \(c=7\), return \((r,\lambda)=(P_\mu,1)\). The entire cycle is \((T^j(r))_{0\leq j<\lambda}\). Equivalently, a lookup without stored labels constructs this same cycle set from the listed representatives and lengths, then iterates the frozen transition from the allowed seed, testing membership at indices \(0,1,\ldots,444\) and stopping on the first hit. The transition in that lookup can use trial division up to the square root of each sum, taking the first divisor if it exists. The acceptance result and L9 guarantee that this loop stops. L8 gives the least entry and period. The first observed repeat is at \(\mu+\lambda\), since all indices before \(\mu\) have no later equal state and the first \(\lambda\) successive states on the cycle are distinct.
\paragraph{§5(ii). Formal alignment.} The mathematical divisor specification and positive-orbit transport are proved in L11. The equality orientation in S8a-orientation follows with the displayed premise types. The candidate omits the actual declarations, so their elaboration and kernel acceptance are open. The replay in §5(i) supplies the concrete arithmetic evidence for L9 and S7. Lean acceptance of the concrete checker and the resulting bounded classification theorem are open.

## Known limitations

- The proved substatement is the finite eventual-cycling and exact classification claim, by exhaustive exact arithmetic verification. The frozen statement additionally requires Lean formalisation. Both open Lean issues remain unresolved.
- No Lean source was added and no Lean declaration or certificate was kernel-checked in this turn. The candidate's local orientation claim has been narrowed to the explicitly stated types.