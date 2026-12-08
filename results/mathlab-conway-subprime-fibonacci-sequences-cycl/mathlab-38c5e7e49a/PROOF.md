# Proof

Evidence for the main statement: UNVERIFIED — No evidence beyond a model's claim.; EMPIRICALLY_SUPPORTED — Computations agree on the tested cases only. Not a proof.; PARTIAL_RESULT — Only part of the statement (or a weaker statement) was established..

> Status labels are produced from MathLab's evidence ledger. A reviewed proof is not a machine-checked proof unless marked FORMALLY_VERIFIED.

\textbf{§1. Concrete bounded acceptance (proved).} The reproduced execution accepted a single compact certificate. The ordered audit gave $39{,}193{,}030$ non-coprime seeds, $21{,}886{,}327$ coprime base seeds, $32{,}116{,}210$ outside-base coprime seeds of composite sum, and $6{,}784{,}434$ outside-base prime-sum seeds. The base loop checks every required row. The prime loop enumerates every required ordered split by $\max(1,m-N)\le a\le\min(N,m-1)$ and $b=m-a$, excluding the base. The catalogue, base and prime passes evaluated respectively $250$, $31{,}801{,}373$ and $45{,}288{,}560$ exact transition occurrences. The base and prime passes evaluated respectively $3{,}382{,}169$ and $29{,}448{,}816$ occurrences sourced outside $R_N$. The largest tested sum was $3{,}120{,}275$ and $12$ calls used the trial-division branch. The largest base rank, base return length and prime descent length were $442$, $90$ and $108$. Exhaustiveness follows from the loop bounds, guards and reductions in S7-coverage.

\textbf{§2. Exact per-seed lookup (proved).} A positive base row of rank $r$ gives an exact prefix of length $t>0$ avoiding $U$, followed by an equal-label row of rank $r-t$, certified by additive equality. Strong induction on rank gives exact first entry. Outside the base, composite steps strictly decrease $\Phi$ and accepted prime segments strictly decrease $\Phi$ at their endpoint. The earlier prime-segment states have $\Phi\ge 2(B+1)>2B+1\ge\Phi(u)$ for every $u\in U$. Strong induction on $\Phi$ gives exact classification for all bounded coprime seeds. The non-coprime prefix either enters an allowed fixed diagonal or adds its length to the exact coprime classification. The executable lookup returns the canonical cycle, $\lambda$, $\mu$, $P_\mu$ and $\mu+\lambda$. For $(9999,9998)$ the run returned the period-$19$ cycle, $\mu=50$, $P_\mu=(17,43)$ and first-repeat index $69$.

\textbf{§3. Complete catalogue (proved).} There are $10{,}004$ attained cycles up to rotation. For every $2\le d\le9999$, the cycle $[(d,d)]$ has least period $1$, witness $(d,d)$ and witness entry index $0$. Each list below represents the ordered cycle of pairs $(u_i,u_{i+1\bmod\lambda})$ in canonical rotation. The triples give least period, allowed witness and witness first-entry index. Total lookup and checked witnesses give both directions of catalogue exactness.

$(10,(4,3099),7)$ \quad $[127,509,318,827,229,528,757,257,507,382]$.

$(11,(2,615),8)$ \quad $[37,199,118,317,145,231,188,419,607,513,560]$.

$(18,(1,1),37)$ \quad $[13,61,37,49,43,46,89,45,67,56,41,97,69,83,76,53,43,48]$.

$(19,(1,62),10)$ \quad $[17,43,30,73,103,88,191,93,142,47,63,55,59,57,58,23,27,25,26]$.

$(56,(1,36),25)$ \quad $[89,433,261,347,304,217,521,369,445,407,426,119,109,114,223,337,280,617,299,458,757,405,581,493,537,515,526,347,291,319,305,312,617,929,773,851,812,1663,825,1244,2069,3313,2691,3002,5693,1739,3716,1091,437,764,1201,655,928,1583,837,1210]$.

$(136,(1,4),6)$ \quad $[7,31,19,25,22,47,23,35,29,32,61,31,46,11,19,15,17,16,11,9,10,19,29,24,53,11,32,43,25,34,59,31,45,38,83,11,47,29,38,67,35,51,43,47,45,46,13,59,36,19,11,15,13,14,9,23,16,13,29,21,25,23,24,47,71,59,65,62,127,63,95,79,87,83,85,84,13,97,55,76,131,69,100,13,113,63,88,151,239,195,217,206,141,347,244,197,147,172,29,67,48,23,71,47,59,53,56,109,55,82,137,73,105,89,97,93,95,94,63,157,110,89,199,144,49,193,121,157,139,148,41,63,52,23,25,24]$.

\textbf{§4. Lean soundness and concrete application (unproved).} The remaining obligations are kernel-checked proofs of transition agreement and checker soundness, then concrete acceptance and ordered-domain exhaustion for the shared certificate and their application in \texttt{mathlab\_main}.

## Known limitations

- The different statement consisting of bounded eventual repetition and exact classification without the Lean requirement is proved by the exhaustive executable check and the mathematical soundness argument. The frozen statement remains partial because Lean soundness and concrete Lean acceptance have no kernel-checked proof here.
- The certificate is delivered by deterministic regeneration with implicit segment expansion. The JavaScript body ran in V8. The Python and Node wrapper was not executed in this environment.