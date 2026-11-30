# Independent spot check, §5, question 9

The construction and both equations hold in lines 381–405 of manuscript/latex/sections/04-theory-extensions.tex.

Reviewer: Codex agent /root/s5rr_spot (independent derivation).

Reviewed commit: 3f20f4380a21f3d12403018fbcbc99df8986a8fb.

Frozen manifest SHA-256: 1fcd46dbcc9a49ee8a4e75124b15ecf15392c14d929265ae14504ee63b69c407.

Fix the indicated program with halting set $A$. Decode $k=\langle x,s\rangle$ and simulate through stage $s$, including the initial configuration at stage zero. This decides whether its first halt on $x$ occurs at $s$. The set $D$ of successful codes is recursive, and projection maps $D$ bijectively onto $A$ since each halting computation has exactly one first halting stage.

With $\mu$ denoting least-number search, put
$$
d(0)=\mu k\,[k\in D],\qquad
d(n+1)=\mu k\,[k>d(n)\ \land\ k\in D].
$$
Infinitude makes $D$ unbounded, so each search terminates. Each $k\in D$ occurs at index $\#\{j<k:j\in D\}$. Thus $d$ is a total recursive bijection onto $D$, and $e(n)=p(d(n))$ is a total recursive injection with range $A$.

The search $r(x)=\mu n\,[e(n)=x]$ is partial recursive and halts exactly on $A$. Injectivity makes $n$ the unique witness for $x=e(n)$, giving $r(e(n))=n$ for all $n$. For $x\in A$, the witness gives $e(r(x))=x$. Off $A$, $r(x)$ diverges. Hence
$$
r e=1_{\mathbb N},\qquad e r=e_A=\bar r.
$$
Since $e_Ae=e$ and $r e_A=r$, these arrows act between the claimed split objects. Their restrictions are the respective source identities $1_{\mathbb N}$ and $e_A$, so both are total there. The inverse equations then also give inverse postcomposition functors on the total slices, hence equivalences of their partial-map categories.
