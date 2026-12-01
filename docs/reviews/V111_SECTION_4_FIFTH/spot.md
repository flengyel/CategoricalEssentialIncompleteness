# Section 4 spot check

**Pass.** At commit 9bf475f7da89868b92da75e46ad7860fcb2e6831, the least range survives arbitrary choices of splittings, and the validity factor is total and unique. This check covers the range calculation (Section 4, lines 82–94) and the image factor (lines 113–154).

Write $M=m_d$, $R=r_d$, $p=F(\operatorname{ran} f)$, and $g=\widehat F(f)$. The identity $df=f$ gives $\operatorname{ran} f\le d$, so its underlying restriction idempotent is also least among those on the split object. On the chosen target splitting, $R p M=\overline{pM}$ by the restriction axiom $pM=M\overline{pM}$ and $RM=1$. Thus the proposed range is a restriction idempotent. It fixes $g$ because $pF(f)=F(f)$ and $MR=F(d)$.

If a restriction idempotent $q$ fixes $g$, then $M q R=F(d)\overline{qR}$ is a restriction idempotent. Since $F(f)=M g r_e$, one has $(M q R)F(f)=M q g r_e=F(f)$. Leastness gives $p\le M q R$. In particular $q(RpM)=R(M q R)pM=RpM$, proving leastness after compression.

In the partial-map target write $c=\widehat F(c_{A,S})$, $m=\widehat F(m_A)$, $r=\widehat F(r_A)$, and let $v^\dagger$ be the partial inverse of the validity mono. From $c=vk$ it follows that $d_Wc=c$, whence $mr=\operatorname{ran}(c)\le d_W=vv^\dagger$. Since $rm=1$, this gives $d_Wm=m$. Consequently $h=v^\dagger m$ satisfies $vh=m$, and $\bar h=\overline{vh}=1$ since both $v$ and $m$ are total. Monicity of $v$ in the total category gives uniqueness.

A finite partial-function test uses a target idempotent supported on $\{s_0,s_1,s_2,s_3\}$ inside a five-element set. Choose the splitting injection $M$ taking $(A,B,C,D)$ to $(s_2,s_0,s_3,s_1)$. Take a source with three supported inputs, sent respectively to $s_2,s_2,s_1$. The compressed range is the identity on $\{A,D\}$. Omitting $D$ loses the third input, and omitting $A$ loses the first two. Let the proper validity injection send $(P,Q,R_0)$ to $(A,C,D)$. For an image representative sending $(u,v_0)$ to $(D,A)$, the unique factor sends $(u,v_0)$ to $(R_0,P)$. This tests a relabeled splitting, repeated conclusions, and a validity mono strictly larger than the image and strictly smaller than the codomain.
