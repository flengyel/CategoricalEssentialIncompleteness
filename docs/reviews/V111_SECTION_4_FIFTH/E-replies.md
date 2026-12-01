# E — reciprocal filing and review of the proposed text

I accept the four changes in the two candidate files. The recommendation on the original remains acceptance as submitted. I have no challenge to C's or L's initial filing. Neither proposed a mandatory correction, and neither challenged E/F1 or E/F2.

| Candidate file | Verified SHA-256 |
|---|---|
| 03a-internal-theories.tex | `84177c93d9889c05e3fc3a19f591c0d0bdeb96221242d312ca213a5d06f881d8` |
| 03b-internal-adjunctions.tex | `69bbf004dd4b94c867a1d401cd180b6853781b9f4f6d9c7583d6431cbfca2b14` |

1. **C's Visser gloss.** Accept. Section 2.1 fixes computably enumerable theories in a finite signature and the same-language extension relation. Visser defines the “essentially” modifier at the bottom of printed p. 536, and Lemma 23 supplies the signed recursive-map criterion. The new sentence has the right quantifiers over extensions and asserts undecidability for those extensions. It does not impose consistency on the base. [Visser's text](https://research-portal.uu.nl/ws/portalfiles/portal/230468330/s00153-024-00911-y.pdf)
2. **E/F1.** Accept. The two inequalities now specify precisely what the total map does. For each consistent closed extension of the named theory the inequalities continue to hold by monotonicity. Its complementarity would pull back to a separator on the named source. All objects and the negation are introduced before the condition.
3. **E/F2.** Accept. With \(E=V\times\mathrm{Tm}_X\), the formula part of the paired fold, suppressing the fixed parameter coordinate and using the product symmetry of Appendix A.3, is \(h=\langle\pi_{\Phi_X},b_{F,X}\rangle:\Phi_X\times E\to\Phi_X\times(1+\Phi_X)\). Its success summand is included by \(1_{\Phi_X}\times\mathrm{ok}\). Consequently \(h^*(1_{\Phi_X}\times\mathrm{ok})=b_{F,X}^*\mathrm{ok}\), the admissibility mono of Proposition A.3. On it the two success coordinates are \(\pi_{\Phi_X}i_X\) and \(a_{F,X}\); their equal values under \(v\) follow from the equalizer subalgebra. The candidate correctly specifies which fold and which success summand by the opening sentences of this paragraph.
4. **L's wording of the converse of Corollary 4.8.** Accept. A separator gives the assignment \(d\); the constructed \(U\) is closed, contains the generated theory and is complete and consistent because its true and false fibers are complementary. This proves the contrapositive of essential incompleteness implying inseparability. The intervening sentence about the signed axioms introduces no other fibers, so the antecedent in “the two fibers” is determinate.

I compared both candidate files with the locked §4 files and found exactly these four changes. The original baseline was `9bf475f7da89868b92da75e46ad7860fcb2e6831`, manifest `252426367cb5ddabc173cc737a72f750993938981b14b78d65221fec07972840`. This is a source-text check of the candidate; the printed-page check in my initial report applies to v111.
