# Reader G’s reconciliation with reader F

Both independent readings pass the printed v111 manuscript at commit e4d8627d3125f635e5f8d5996449d9a46174758a. Neither found a mathematical error, missing hypothesis, or required substantive editorial change. The sole additional observation in G concerns a line break on p. 105. It has no effect on a result or on a reader’s ability to recover the proof.

I first read F after sealing G. The SHA-256 of F’s original report is ab2cdbce15e989ba97501a92e2564f0f51dca9f5f6c855240dc8490327f0f6c4. G’s is 625b3e013143be8e4cdb14832f23b75b037c778c36d95db8906d077edeb05cfe. Both reports identify the same 29-file manifest and the same 108-page PDF. Both original reports remain available verbatim.

| Printed anchor | Reconciled finding |
|---|---|
| §4.1, p. 16 | The chosen $A$ requires the initial $H_A$-algebra and its image mono $m_A$ requires a partial inverse to represent the displayed range. The subsequent definition assumes the algebras for every sentence subobject and tests consistent closed extensions. F explicitly observes that the definition requires no partial inverse for each candidate extension. This follows from the subobject formulation and agrees with G. |
| Theorem 3.1, pp. 13–14 | Both readings obtain the contradiction from the target identity $1_{FU}=F(1_U)\ne0_{FU}$, totality of $Fg$, and the identity $\operatorname{ran}(Fg)Fg=Fg$. |
| §9, p. 66 | Both distinguish the program index $d$ from the rational index $j$ that can depend on the representation and the precision. Lemma 9.3 uses the actual specialized program $h(e)$ as the coordinate. |
| Propositions 10.7–10.8, pp. 81–83 | F’s check of the target equality operation $e\circ(a\times a):N_\Delta^2\to Y$ agrees with G’s reading of the syntax argument. For strictness both reports use the same two-element structure at a fixed endpoint, the choices $x=0,y=1$, and the equation $k_i(\chi)=\top_i$. Both retain the conservativity argument as printed. |
| §E.4, p. 105, lines after the display | G identified a break after “meet-” with the letter “s” alone at the next left margin. It is visible in the printed PDF. F did not flag it. This is optional galley polish. |

**Disposition of the galley trial.** In a private copy of the source, boxing “meets” alone brought that word together but caused a 4.64832 pt overfull line alongside the long Lean declaration. I withdraw that particular implementation suggestion from G’s report. In a second private trial, the two sentences immediately after the display read “The inverse images are equal. Their meet is $(Fg)^*(PN)=0$, so both are zero.” The result still had 108 pages and no overfull box. The equation follows from the preceding equalities and disjointness of $P$ and $N$. A successful purely typographical repair preserving the original sentence is preferable. This reconciliation makes no claim about a version built with another repair. Neither trial altered the frozen edition.

Both readings concern the mathematical content and exposition in the printed paper. Their shared verdict is independent of a separate verification of any theorem in Lean.
