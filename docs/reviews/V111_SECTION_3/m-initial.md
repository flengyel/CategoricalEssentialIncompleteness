# M. Restriction categories and the diagonal comparison

M independently read the printed §3 (pp. 13–15), the conventions of §2, and the cited construction in Appendix C of *Logical consequence and essential incompleteness in recursion categories*, v111, Git `70117336690c3af8c5bc7103975b698d0fd0e908`. Snapshot manifest SHA-256 `1c5a2fc5955f607fb289c8cb75ad66ca3b2eb930817b5a65df940b1d2a0a109a`. **Vote on mathematical soundness of §3 as stated: yes.** I recommend a minor expository revision.

## A. Hard blockers

None. The following reconstructions use the manuscript’s local definition of range functor and its agreement axiom for ranges.

- **Theorem 3.1.** The Turing property supplies a total parameter $g$ for $(\zeta^{-1}\ell)\pi_2$. Precomposing with $\langle 1,g\rangle$ and postcomposing with $\zeta$ gives $hg=\ell g$. Thus $H E=sE$ for $H=\chi^{-1}Fh$ and $E=Fg$. The two coproduct injections jointly determine $F(\varepsilon_i)\chi=\chi\varepsilon_i'$, since $F$ preserves absorbing zeros. Postcomposition with the total isomorphism $\chi$ preserves restrictions, so $H^*\varepsilon_i'=\overline{F(\varepsilon_i h)}=F(a_i)$. Consequently $E^*N=E^*F(a_0)\le E^*P$ and $E^*P=E^*F(a_1)\le E^*N$. Their common value equals their meet, $E^*(PN)=0$. For any total $g$ with these zero inverse images, $PE=NE=0$. With $r=\operatorname{ran}(E)$ the range agreement axiom applied to $E$ gives $Pr=Nr=0$. Commutation of restriction idempotents gives $r[P,N]=0$. Range agreement applied to $[P,N]$ gives $r(P\vee N)=0$. Totality implies $\bar E=F(1_U)$, so $r=0$ would imply $E=0$ and $F(1_U)=0$.
- **Corollary 3.2.** A complement has $P\vee N=1_{FU}$, contrary to the last conclusion of the theorem if both $s$ and a lift exist. This leaves open the possibility of a target conditional without a lift.
- **Corollary 3.3.** $h^*$ preserves meets and zero, so the disjoint summand idempotents have disjoint inverse images. For any separating $c,c'$, the two morphisms $\varepsilon_0\ell_c$ and $i_0c'$ agree after $c$ and $c'$, hence after $[c,c']$. Its range is $1_U$, so they agree. The second summand gives $\varepsilon_1\ell_c=i_1c$. Totality of the injections identifies the restrictions with $c',c$. The hypotheses in §2.2 ensure that $F(c),F(c')$ remain complementary. The image of $\ell_c$, expressed in the target coproduct coordinates, is exactly the forbidden lift in Corollary 3.2. The proof needs neither a section for every morphism nor a product-preserving $F$.
- **Proposition 3.4.** Write $f=i_1c$, $f'=i_0c'$. Their restrictions are $c,c'$. For any common upper bound $t$, the two restriction-order equations say $tc=f$ and $tc'=f'$. Taking restrictions gives $\bar t c=c$, $\bar t c'=c'$, whence $1_X=c\vee c'\le\bar t$. The join asserted by the hypotheses is such an upper bound. There is no assumption that composition distributes over joins.
- **Section 3.3.** I checked the original journal article, Di Paola and Heller, *Journal of Symbolic Logic* **52** (1987), pp. 597, 601, 612, 615, 617, 621, 625–626. Their §8 assumes a recursion category, and Theorem 8.15 assumes it is $c^+$-dominical. Defs. 6.1–6.2 supply a section of each morphism. Def. 7.1 gives both coproduct compatibility conditions stated here. Given a separating complement, the proof of their Prop. 7.7 with the **second** member as its complemented idempotent produces a total conditional. The proof of 8.15 takes its total index and shows both separator inverse images vanish. Their last step applies preservation of binary joins by inverse image (Prop. 7.2(iii)). The manuscript's alternative via range agreement gives the same contradiction for $1_X\ne0_X$.
- **Stress tests.** For the category with one object and a single morphism $0=1$, every categorical axiom and the Turing property hold; $a_0=a_1=P=N=0$, and $P\vee N=1$. Thus the nontriviality qualification in 3.1, 3.2, 3.3, and the rendering of 8.15 is substantive. For Appendix C, a lift of any indicated target conditional would be total because its two inverse images cover $\mathbb N$. Its recursive output tag would decide the nonrecursive separator $A$. This witnesses the difference between complementation and the existence of a source conditional.

## B. Major weaknesses

None established.

## C. Minor issues

**M/F1 — missing explanation of the historical comparison, p. 15, §3.3, “Di Paola and Heller's diagonal argument would give a total”.** The text accurately cites a consequence of their proof but omits how their choice and coproduct assumptions supply precisely the conditional used earlier on pp. 13–14. Its closing sentences repeat Theorem 3.1. Explain the source of the conditional and the different treatment of its two inverse images. Suggested wording: “Given a complementary separator $c,d$, the proof of their Proposition 7.7, applied to $d$, supplies a total $f:X\to X+X$ whose first and second summand inverse images are $d$ and $c$, respectively. In the proof of Theorem 8.15 a total index $g:X\to X$ for $f$ satisfies $g^*c=g^*d=0_X$. Since inverse image preserves binary joins in their setting, $1_X=g^*(c\vee d)=g^*c\vee g^*d=0_X$.” Cite pp. 615, 617, 625–626, and retain the conclusion under $1_X\ne0_X$. The comparison can finish with the two applications of range agreement to $Fg$ and $[P,N]$ in 3.1. Failure mode: ambiguous attribution of the proof's last step when read quickly; evidence: source comparison. Local repair; no theorem change. Knuth–Larrabee–Roberts, Stanford report, §1 points 10–12 and §4, favor explaining the structural role of the cited construction.

**M/F2 — terminology, pp. 14–15, “diagonal domains”.** In the proof of Corollary 3.3 these are the two restriction idempotents $a_0,a_1$ on $U$. “The restriction idempotents $a_0,a_1$ are disjoint” identifies the maps without switching to Di Paola–Heller's historical terminology. The concluding sentence of §3.3 can refer to “these two restriction idempotents”. This is an application of the author's terminology and §1 point 14 on consistency. The usage is defined in §2.1 and causes no mathematical error.

## D. Cross-section consistency

Appendix C agrees with the order of the conditional’s two summand inverse images. Section 4.2 applies the range calculation in Theorem 3.1, and the Miller and cosheaf applications invoke the source corollary. Neither 3.1 nor 3.3 asserts arbitrary inverse images preserve joins. No correction to existing hypotheses or downstream citations is required. The original §2 and §3 definitions and forward references suffice to read both statements and proofs.

## E. Answers fixed before filing

1. $P=s^*(0_{FU}+1_{FU})$ is the **second** summand inverse image; $N$ is the first.
2. No. Theorem 3.1 uses preservation of meets and zero by inverse image and range agreement on two morphisms, $E$ and $[P,N]$.
3. Leastness of the common upper bound of $i_1c,i_0c'$ is unnecessary for its two restrictions and totality. The join hypothesis names that morphism in the statement. The join $c\vee c'=1$ of restriction idempotents is used for totality.
4. Def. 8.14 and Thm. 8.15 give **recursive inseparability** for the two diagonal summand domains of a Turing morphism to $X+X$, in a $c^+$-dominical recursion category. It is the total index with the two zero inverse images under a supposed separator, exhibited on p. 626, that the manuscript invokes. The nontriviality qualification makes the resulting contradiction valid. Effective inseparability is separately defined in 8.17 and is not the conclusion used here.

No non-negotiable changes are required for acceptance on mathematical grounds. KLR's §§15–17, including Knuth's handout, support distinguishing suggestions to improve exposition from the verdict on correctness.

## F. Scope

I did not check a new Lean build, the preservation theorems beyond their stated uses in this section, or the remaining chapters in full. No open proof obligation or hard blocker for §3 was found. The proposed historical clarification is substantiated by the original article.
