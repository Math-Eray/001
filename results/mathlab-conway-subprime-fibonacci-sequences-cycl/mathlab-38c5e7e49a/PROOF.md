# Proof

Evidence for the main statement: UNVERIFIED — No evidence beyond a model's claim.; EMPIRICALLY_SUPPORTED — Computations agree on the tested cases only. Not a proof.; PARTIAL_RESULT — Only part of the statement (or a weaker statement) was established..

> Status labels are produced from MathLab's evidence ledger. A reviewed proof is not a machine-checked proof unless marked FORMALLY_VERIFIED.

\paragraph{§5(i) Exhaustive certificate and classification.} The first-return certificate is generated and checked by the code below. This addresses iss\_782f10a1a3a9422c at S7-retained, S7-classification, and §5(i). The slot bijection, factor predicates, first-return checks, rank descent, and minimality are justified above. The acceptance pass returned \(99{,}980{,}001\) covered slots, \(24{,}999{,}412\) transition occurrences sourced outside the box, and \(10{,}248\) rank-zero slots. The maximum first-entry index was 444, attained at \((3723,7377)\). The counts in class order \(0,1,2,3,4,5,7\) were \((46976286,47314027,2238032,3090300,34518,6308,320530)\).

The six nonsingleton cycles are specified by their initial pair and least period. In each row the remaining states are obtained by taking the indicated number of successive states starting at the representative, using the exact transition below. The witness columns give the allowed seed, first-entry index, and entry pair.
\[
\begin{array}{c|r|c|r|c}
\text{representative}&\lambda&\text{seed}&\mu&\text{entry pair}\\
(13,61)&18&(1,1)&37&(48,13)\\
(7,31)&136&(1,4)&6&(11,9)\\
(89,433)&56&(1,36)&25&(119,109)\\
(17,43)&19&(1,62)&10&(23,27)\\
(37,199)&11&(1,6946)&41&(37,199)\\
(127,509)&10&(4,3099)&7&(757,257)
\end{array}
\]
The remaining cycles are precisely \(\{(d,d)\}\) for \(2\le d\le9999\), each with least period 1 and witness \((d,d)\) at index zero. For any allowed seed, \verb|accepted.lookup(a,b)| returns its full cycle in the checked rotation, its entry pair, its least period, and its first-entry index.

\begin{verbatim}
function verify() {
  const B=9999, N=B*B, M=2048**2, BUSY=65535, FUEL=1024;
  const spec=[[13,61,18,1,1,37],[7,31,136,1,4,6],
    [89,433,56,1,36,25],[17,43,19,1,62,10],
    [37,199,11,1,6946,41],[127,509,10,4,3099,7]];
  const must=(ok,msg)=>{if(!ok) throw Error(msg);};
  const f=new Uint16Array(M+1);
  for(let p=2;p*p<=M;p++) if(f[p]===0)
    for(let n=p*p;n<=M;n+=p) if(f[n]===0) f[n]=p;
  for(let n=2;n<=M;n++) {
    const p=f[n];
    must(p===0 || (p>=2 && p<n && n%p===0),'divisor');
  }
  for(let p=2;p*p<=M;p++) if(f[p]===0)
    for(let n=p*p;n<=M;n+=p)
      must(f[n]>0 && f[n]<=p,'least divisor');

  function next(a,b) {
    const n=a+b;
    must(Number.isInteger(a) && Number.isInteger(b) &&
      a>0 && b>0 && n<=M,'sum guard');
    return f[n]===0 ? n : n/f[n];
  }
  const inside=(a,b)=>1<=a && a<=B && 1<=b && b<=B;
  const id=(a,b)=>(a-1)*B+b-1;
  const first=i=>Math.floor(i/B)+1;
  const second=i=>i%B+1;
  const W=new Uint16Array(N);
  const roots=[];
  const cycles=[];
  function root(a,b,c) {
    must(inside(a,b),'cycle outside box');
    const i=id(a,b);
    must(W[i]===0,'overlapping cycle states');
    W[i]=c+1;
    roots.push([i,c+1]);
  }
  for(let c=0;c<spec.length;c++) {
    const [u,v,period]=spec[c];
    let a=u,b=v;
    const cycle=[];
    for(let k=0;k<period;k++) {
      root(a,b,c);
      cycle.push([a,b]);
      const t=next(a,b); a=b; b=t;
    }
    must(a===u && b===v,'cycle closure');
    cycles.push(cycle);
  }
  for(let d=2;d<=B;d++) {
    root(d,d,7);
    must(next(d,d)===d,'fixed point');
  }

  let length=0, outside=0;
  function segment(i) {
    let a=first(i),b=second(i);
    for(length=1;length<=FUEL;length++) {
      if(length>1) outside++;
      const t=next(a,b); a=b; b=t;
      if(inside(a,b)) return id(a,b);
    }
    throw Error('return fuel');
  }
  // Generator
  const path=[], lengths=[];
  for(let i=0;i<N;i++) {
    let j=i;
    while(W[j]===0) {
      W[j]=BUSY;
      path.push(j);
      j=segment(j);
      lengths.push(length);
    }
    let value=W[j];
    must(value!==BUSY,'unlisted cycle');
    while(path.length) {
      value+=8*lengths.pop();
      must(value<BUSY,'storage');
      W[path.pop()]=value;
    }
  }

  // Acceptance pass. Count only transitions in checked return segments.
  outside=0;
  let zeros=0,maxRank=0,maxSeed=0;
  const counts=Array(8).fill(0);
  for(const [i,value] of roots) must(W[i]===value,'root label');
  for(let i=0;i<N;i++) {
    const value=W[i];
    must(value>0 && value<BUSY,'label');
    const c=(value-1)%8,h=Math.floor((value-1)/8);
    must(c!==6,'class');
    counts[c]++;
    if(h>maxRank) {maxRank=h;maxSeed=i;}
    if(h===0) zeros++;
    else {
      const j=segment(i);
      must(value===W[j]+8*length,'return label');
    }
  }
  must(zeros===roots.length,'extra roots');

  function lookup(a,b) {
    must(Number.isInteger(a) && Number.isInteger(b) && inside(a,b),'seed');
    const v=W[id(a,b)]-1;
    const mu=Math.floor(v/8),c=v%8;
    for(let k=0;k<mu;k++) {const t=next(a,b); a=b; b=t;}
    const entry=[a,b];
    if(c===7) {
      must(a===b && 2<=a && a<=B,'fixed entry');
      return {cycle:[entry],period:1,mu,entry};
    }
    const cycle=cycles[c];
    must(cycle.some(([u,w])=>u===a && w===b),'cycle entry');
    return {cycle:cycle.map(pair=>pair.slice()),period:cycle.length,mu,entry};
  }

  const witnesses=spec.map(([u,v,p,a,b,mu])=>{
    const w=lookup(a,b);
    must(w.mu===mu && w.period===p &&
      w.cycle[0][0]===u && w.cycle[0][1]===v,'witness');
    return {seed:[a,b],mu:w.mu,entry:w.entry};
  });
  return {lookup,report:{covered:N, outside, zeros, maxRank,
    maxSeed:[first(maxSeed),second(maxSeed)], counts,witnesses}};
}
const accepted=verify();
console.log(JSON.stringify(accepted.report));
\end{verbatim}

\paragraph{§5(ii) Lean obligations.} Issue iss\_1652779b4e454d6b remains open at S8a and S8a-orientation because the transition and rank soundness proofs above have no kernel-checked Lean declarations. Issue iss\_7ce2ae9d15d14400 remains open at S8b and L14 because the concrete acceptance facts have no Lean proofs and the bounded application has no kernel check.

## Known limitations

- The finite verification and exact classification component was completed with the included ECMAScript checker and the proved soundness argument. The full frozen statement, which also requires Lean formalisation and concrete kernel acceptance, remains partial.
- For iss_782f10a1a3a9422c the supplied code is a checked replacement for the unavailable retained implementation. It uses the same first-return rank argument and adds one to the stored rank word so that zero can mark an unfilled slot.