# Whole-manuscript confirmation H · version 111

I found no mathematical error at the printed hypotheses or required copyedit in the final 108-page galley of Florian Lengyel’s *Logical consequence and essential incompleteness in recursion categories*. The final change repairs the line break in Appendix E.4 on p. 105. The theorem statements, derivations, prose and bibliography carry over in full from my independent reading of the preceding edition.

## Edition and scope

I verified commit `53366efb913f5b7f58d0b1eb962f46fa787f16dd` in the repository and retrieved its release manifest at that full SHA. All 29 published path-and-checksum pairs agree with the checksums I verified against the frozen galley. Both PDF copies match the proof I compared page by page. The source ZIP passes its integrity check, and all 26 TeX members match the frozen printed inputs. The remaining member is the source README.

| Verified artifact | SHA-256 |
|---|---|
| Frozen comparison manifest | `3dd9329e86888b9551b6e435a77d3e2189bf6543988f9ae54d0d5771ce9936ff` |
| Published 108-page PDF | `aa62980d4604ac366bdfaf66dd88e3100510b04e2266c4c7914c98187eab0395` |
| Published source ZIP | `5f8545b11f55dd80fe014a07d3c4f5d8e905306b29b68db7dd3e335322807e56` |

I used my own full reading of the recursive TeX input at `e4d8627d3125f635e5f8d5996449d9a46174758a`, then compared the complete final reading-order input, extracted page text and rendered pages with that edition. Removing the two typesetting controls from the final recursive input recovers exactly the predecessor’s text. I reread the changed page, its displayed equations, declaration, succeeding arguments and footnotes in the final PDF.

## Mathematical reading

| Printed unit | What the argument establishes or needs |
|---|---|
| Front matter and §1 | The opening question concerns extending prescribed positive and negative atoms. The abstract supplies PA consistency for the arithmetic example. The free theory’s universal assignment explains which interpretations the construction classifies. |
| §§2–3 | Restriction order, ranges, the represented subobjects and the parameter property determine the ambient hypotheses. The crossed summand pullbacks give disjoint inverse images. Range agreement and the nonzero target identity produce the strict inequality. |
| §§4–5 | The deduction object generates the sentence image for the chosen axiom subobject. Negation, consistency and completeness then give the test for every closed extension in the same language. Evaluation at the logical theorem recovers a base extension from the slice. |
| §§6–7 | Provable equality of graphs gives the predicate presentation. Finite witnesses support the syntax and deduction constructions. The interpretation uses the standard model to read codes and the chosen model for validity. The ultrapower factorization respects that distinction. |
| §8 | The diagonal construction yields a uniform sentence morphism for consistent indexed extensions. Relabeling identifies the numerical proof object with the standard one. The signed theory’s consistency argument uses the positive leaves of both derivations in one valuation. |
| §9 | A finite cover detects unanimity over the name fiber. The fixed-point coordinate in the reduction uses the specialized program index. The arithmetic of the cuts and the reductions to provability and refutability supply the two inseparability assertions. |
| §10 | The endpoint constructions and central evaluation have different Turing behavior. In Proposition 10.7 the operation $e\circ(a\times a)$ gives the equality branch on a pair of variables in an arbitrary two-sorted target. In Proposition 10.8 and its following paragraph a single two-element structure and erasure prove the strict inclusion. |
| Appendices A–B | Syntax tests, substitution, descent to the conclusion image and rule instances support the generated theories. The diagram presentation computes the endpoint domains, center domain and ranges used in §10. |
| Appendices C–D | The nonrecursive set in the conditional-lifting example obstructs a total recursive choice of tag. The family of countable models detects graph inequivalence. The quotient argument under extension and the special case of complete true arithmetic have separate hypotheses. |
| Appendix E and bibliography | The seven Lean reading notes follow applications already proved in the text. E.4 uses equality and disjointness of the inverse images, E.5 transports closure under evaluation, and E.6 fixes the sentence uniformly in the index. The bibliography retains the 45 cited entries from the full reading. |

## Independent answers to the four reading questions

1. **§4.1, p. 16.** The displayed generated theory starts from the specified axiom subobject $i_A:A\hookrightarrow S$ and assumes the initial $H_A$-algebra over $\Phi$. Its sentence-conclusion image $m_A:T_{A,S}\hookrightarrow S$ gives the sentence theory. The definition that follows assumes initial $H_U$-algebras for every sentence subobject $U\hookrightarrow S$. It requires $T_{A,S}$ to be consistent and every closed, consistent $U$ extending it to satisfy $U\vee\nu^*U\ne\top$.
2. **Theorem 3.1, pp. 13–14.** The identity is $F(1_U)=1_{FU}\ne0_{FU}$. Write $E=Fg$ and $r=\operatorname{ran}(E)$. If $r=0$, then $E=rE=0$, so $\bar E=0$. Totality gives $\bar E=1_{FU}$, a contradiction. The equality $r(P\vee N)=0$ now precludes $P\vee N=1_{FU}$.
3. **Strictness after Proposition 10.8, p. 83.** Fix an endpoint $i$. Interpret equality as identity on $\{0,1\}$ and $P_v$ as true exactly when $v\in A_i$. Disjointness of $A_i,B_i$ makes this same structure satisfy the negative axioms. At $x=0,y=1$ the matrix $x=y$ is false. Therefore $\chi=\forall x\,\forall y\,(x=y)$ is false there, whence soundness gives $\chi\notin(T_{\mathrm f})_i$. Erasure gives $k_i(\chi)=\top_i\in(T_{\mathrm p})_i$, hence $\chi\in k_i^*((T_{\mathrm p})_i)$.
4. **§9, equation (15), p. 66.** The coordinate is the program’s own index $d$. If for each name $p\in P_a$ and precision $k$ that program returns an index for a rational approximating the same real $r$ to the stated bound, then $a(d)=r$. The rational index can vary with $p,k$. The reduction specializes the program to $h(e)$, giving $a(h(e))=r_e(a)$.

## Final galley and navigation

The only source changes enclose “meets” in a box and permit a break after an underscore in `range_inf_sup_of_empty_preimages`. In E.4 the two inequalities give $(Fg)^*P=(Fg)^*N$. Inverse image preserves their zero meet, so either side, being equal to its own meet with the other, is zero. The declaration then gives $\operatorname{ran}(Fg)(P\vee N)=0$. The repair keeps “meets” whole and breaks the declaration after `empty_`, preserving every character. The preceding equation, subsequent paragraph, E.5, beginning of E.6 and footnotes 5–8 remain legible.

Independent full-page RGB renders at 90 dpi are pixel-identical on pp. 1–104 and 106–108. The raw extracted text likewise agrees on these 107 pages. On p. 105 the reading-order character stream agrees after joining line ends and resolving the discretionary prose hyphens. The 88 bookmark titles, hierarchy and pages, 376 named destination keys and pages, and targets of all 789 links agree. Vertical positions changed at six destinations on p. 105, namely E.5, E.6 and footnotes 5–8, as expected from the reflow. Theorem 3.1 starts on p. 13, §4.1 remains on p. 16, equation (15) on p. 66, Proposition 10.7 on p. 81 and Proposition 10.8 on p. 82 with the witness on p. 83. The reflow warrants no further adjustment.

This confirmation concerns the printed manuscript and its published source archive. The mathematical and editorial findings come from my independent reading. A fresh Lean kernel run and exhaustive verification of external citations were outside this galley comparison.
