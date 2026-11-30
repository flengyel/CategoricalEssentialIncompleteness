# Independent filing W · Mathematical writing

Accept Section 3 as written. Theorem 3.1, Corollaries 3.2 and 3.3, and Proposition 3.4 are sound. The reversal of the two summands is motivated before its first use, and the comparison with Di Paola and Heller identifies precisely where the proofs diverge.

Florian Lengyel, *Logical consequence and essential incompleteness in recursion categories*, version 111, printed pp. 13–15. Commit `bc3953ac00a53e2a6bb1c1d27d276ed48ae244c7`. SHA-256 of verified snapshot manifest `7352f62589663e873a31cee1245849fea8978824fe7d78813c7768e8ff6e8e4f`. I reconstructed the arguments before reading any other report.

## Existing order

The opening defines the conditional and explains why its summands are reversed. It then proves that the two summand idempotents are complementary. Section 3.1 constructs the total diagonal parameter in the source, compares inverse images in the target, and excludes lifted separators. Section 3.2 obtains source inseparability from the existence of branchwise conditionals, supplies a sufficient join hypothesis, and points to the failure of lifting in Appendix C. Section 3.3 presents the older theorem in its own setting and compares the final inferences. Retain this order.

## Checks and votes

**W/F1 · Theorem 3.1, pp. 13–14 · Yes.** Parameterizing \(u\pi_2\), with \(u=\zeta^{-1}\ell\), supplies a total \(g\). Precomposition with \(\langle1_U,g\rangle\) gives \(\tau\Delta_Ug=ug\), hence \(hg=\ell g\). Only then is \(F\) applied. Put \(E=Fg\), \(H=\chi^{-1}Fh\). The comparison and lift give \(HE=sE\).

**Q1.** On either target injection \(j_t\), both \(F(\varepsilon_i)\chi\) and \(\chi\varepsilon_i'\) give \(F(i_t)\) for \(t=i\) and zero otherwise; coproduct uniqueness identifies the maps. Since \(\chi\) is a total isomorphism, postcomposing a partial map with it preserves the restriction. Consequently
\[
 F(a_i)=\overline{F(\varepsilon_i)Fh}
       =\overline{\chi\varepsilon_i'H}
       =\overline{\varepsilon_i'H}=H^*\varepsilon_i'.
\]
The first equality uses restriction preservation. No product of images under \(F\) is formed. Contravariance of inverse image and \(HE=sE\) exchange the two bounds after \(E^*\). Each pullback is then below the other, and their meet is \(E^*(PN)=0\).

**Q2.** Range disjointness already follows for any partial \(E\) with zero inverse images. From \(PE=NE=0\), range agreement gives \(P\operatorname{ran}(E)=N\operatorname{ran}(E)=0\). Commutation then gives \(\operatorname{ran}(E)[P,N]=0\). A second use of agreement gives \(\operatorname{ran}(E)\operatorname{ran}[P,N]=0\), as asserted. Totality comes from parameterization and is preserved by \(F\); it enters the nonzero argument when \(E=0\) would imply \(1_{FU}=\bar E=0\). Thus the hypothesis \(F(1_U)\ne0\) first rules out zero range and consequently rules out \(P\vee N=1_{FU}\). The phrase “for every such \(g\)” correctly quantifies beyond the particular parameter produced.

**W/F2 · Corollary 3.2, p. 14 · Yes.** Complementarity gives \(P\vee N=1_{FU}\), while existence of both \(s\) and its lift would give \(P\vee N\ne1_{FU}\) by Theorem 3.1. This excludes exactly the joint existence asserted.

**W/F3 · Corollary 3.3, pp. 14–15 · Yes.** Inverse image preserves zero and meets, so \(a_0a_1=0\). For a hypothesized separator \(c,c'\), the restrictions of \(\varepsilon_0\ell_c\) and \(i_0c'\) to each piece coincide. Agreement after \([c,c']\), whose range is \(1_U\), gives equality of those two arrows. Exchanging summands gives the other equality. Totality of the injections yields respective inverse images \(c',c\). The range functor preserves their complementarity and the separator inequalities. Transport by \(\chi^{-1}\) gives exactly the forbidden pair of Corollary 3.2.

**W/F4 · Proposition 3.4, p. 15 · Yes. Q3.** A common upper bound \(k\) suffices for the branch identities and totality. Indeed \(kc=i_1c\), \(kc'=i_0c'\) by restriction order, since the branches have restrictions \(c,c'\). Taking restrictions gives \(c=\bar k c\) and \(c'=\bar k c'\), whence \(1_X=c\vee c'\le\bar k\). The join hypothesis supplies the particular bound designated \(\ell_c\); the proof already states the stronger observation about any bound. No stability of joins under composition is used.

**W/F5 · Section 3.3, p. 15 · Historical comparison accurate. Q4.** I checked the original Di Paola–Heller article, *Journal of Symbolic Logic* 52 (1987), especially printed pp. 597, 601, 612, 615–617, 621, 625–626. Theorem 8.15’s proof on p. 625 applies 7.7 to \(\varepsilon^\perp\), the second separator \(d\) in the manuscript, so the resulting total \(f\) has first inverse image \(d\) and second inverse image \(c\). The written statement of 7.7(ii) allows arbitrary \(Y+Z\); its proof on p. 617 specifically constructs \(X+X\). The parenthetical reference to 7.7 as a “Theorem” on p. 625 refers to the item labeled *Proposition* on p. 617. On p. 626 the authors obtain zero for each inverse image under the total index, use their Proposition 7.2(iii) to pull back the union, and identify the same pullback of the top with the top. They conclude the proposed separator cannot exist. Their printed statement does not separately list \(1_X\ne0_X\); the manuscript correctly states the condition under which that calculation is contradictory. The manuscript then supplies its own alternative: range agreement twice gives \(\operatorname{ran}(g)(c\vee d)=0\), whence \(g=0\) and \(1_X=\bar g=0_X\). Retain both paragraphs and the nonzero qualification.

## Writing evidence and scope

| Passage | Reader task | Recommendation |
|---|---|---|
| §3 opening and Theorem 3.1 | Track which of the two upper bounds is the first inverse image. The prose spells out both the order and its purpose. | Retain. |
| Q1 and Corollary 3.3 | Distinguish source and target coproducts. The typed maps \(H,s_c\), primed idempotents, and the comparison equation do so. | Retain. |
| §3.3 | Identify the step specific to each proof. The first paragraph supplies the hypotheses and each proof ends with its own method. | Retain. |

Section 1.2 previews the conditional and the lift; §§2.1–2.3 supply the restriction order, totality, complementarity, inverse image, range agreement, coproduct comparison, and Turing property before §3 uses them. Section 4.2 applies the range argument on the sentence object. Appendix C uses the same order: the target conditional sends \(A^c\) left and \(A\) right, and a lift would make \(A\) recursive by reading the output tag. I checked the TeX and rendered pp. 13–15, the references to Theorem 3.1, Corollary 3.2, Appendix C and the Di Paola–Heller bibliography entry. The types, primes, zero subscripts and displayed equations are legible.

Donald E. Knuth, Tracy Larrabee and Paul M. Roberts, *Mathematical Writing*, supplied Stanford report CS-TR-88-1193. I read §1, §4 and §§15–17. Section 1, points 10–14 (printed pp. 2–3), calls for prose connecting formulas, motivation, and consistent notation. Section 4 (pp. 9–10) treats definition placement as a matter of what the reader needs. Section 16 (p. 34) distinguishes a supposed error from a presentation that invites a misreading; Knuth’s §17 handout (p. 36) asks for technical accuracy and readability. My application of those principles supports retaining the text.

No hard blocker, major weakness, cross-section inconsistency, or required edit. No open mathematical question in the reviewed portion. The recommendation concerns §3. I did not reprove unrelated sections, check novelty, compile a new PDF, or run Lean.
