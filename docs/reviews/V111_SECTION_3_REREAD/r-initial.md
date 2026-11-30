# R · Recursion categories and historical comparison · Initial filing

**Accept Section 3 as submitted.** Theorem 3.1, Corollaries 3.2 and 3.3, and Proposition 3.4 are sound as stated and proved. The Di Paola–Heller comparison identifies the correct branch, and Appendix C gives the announced failure of lifting.

Florian Lengyel, *Logical consequence and essential incompleteness in recursion categories*, v111, commit `bc3953ac00a53e2a6bb1c1d27d276ed48ae244c7`. Frozen manifest SHA-256 `7352f62589663e873a31cee1245849fea8978824fe7d78813c7768e8ff6e8e4f`. Author-side simulated referee R. The statements and proofs below were reconstructed from the manuscript before exchange with other seats. Page numbers 13–15 refer to the manuscript.

## A. Hard blockers

None. The identities below hold as equalities of partial morphisms in the indicated categories.

**R/F1. Theorem 3.1, pp. 13–14. Yes.** Write $u=\zeta^{-1}\ell$. In the source, apply the Turing property to $u\pi_2$ and precompose $\tau(g\times1)=u\pi_2$ with $\langle1,g\rangle$. This gives $hg=\ell g$ for a total parameter $g$. Only now apply the covariant functor $F$. For $E=Fg$ and $H=\chi^{-1}Fh$ the result is $HE=sE$.

**Q1.** Write $j_t$ for the target injections. The expressions $F(\varepsilon_i)\chi j_t$ and $\chi\varepsilon'_i j_t$ both equal $Fi_t$ for $i=t$ and zero otherwise, by preservation of zero and $\chi j_t=Fi_t$. Thus $F\varepsilon_i\, Fh=\chi\varepsilon'_iH$. Restriction preservation and totality of the isomorphism $\chi$ give
$$F(a_i)=\overline{F\varepsilon_i\,Fh}=\overline{\chi\varepsilon'_iH}=\overline{\varepsilon'_iH}=H^*\varepsilon'_i.$$
The proof never transports a product, a projection, or a diagonal across $F$. Applying $E^*$ yields $E^*F(a_0)=E^*N$ and $E^*F(a_1)=E^*P$. The separator inequalities bound these domains by one another. Their meet is $E^*(PN)=0$, so both vanish.

**Q2.** The orthogonality calculation works for any *partial* $E$ with $E^*P=E^*N=0$. From $PE=NE=0$, range agreement with the zero morphism gives $P\operatorname{ran}E=N\operatorname{ran}E=0$. Commuting domains and copairing gives $(\operatorname{ran}E)[P,N]=0$; agreement again gives $(\operatorname{ran}E)(P\vee N)=0$. Neither $s$ nor $\ell$ is assumed total in 3.1. The constructed $g$ is total, hence $E$ is total. Only at the final inference do we use $1_{FU}=F(1_U)\ne0$: otherwise a zero range would give $E=0$ and $1_{FU}=\bar E=0$. The resulting nonzero range rules out $P\vee N=1$. Equivalently, nonzero $E$ would suffice for that last range inference.

**R/F2. Corollary 3.2, p. 14. Yes.** A reversed conditional with a source lift gives $P\vee N\ne1$ by 3.1, while complementarity gives $P\vee N=1$. Although $s$ must in fact be total here because $P,N\le\bar s$, the lift need only be partial. Totality of its image would not by itself show that the lift is total.

**R/F3. Corollary 3.3, pp. 14–15. Yes.** Disjointness follows by pulling back the zero meet of the summand domains. If $a_0\le c$ and $a_1\le c'$, the branch identities make $\varepsilon_0\ell_c$ and $i_0c'$ agree on each of $c,c'$. Hence they agree on $[c,c']$ and, by range agreement, on its range $c\vee c'=1$. Likewise $\varepsilon_1\ell_c=i_1c$. Taking restrictions gives the reversed pair $c',c$. Section 2 proves that $F$ preserves joins via ranges of copairings, so $F(c),F(c')$ are complementary. The map $\chi^{-1}F\ell_c$ and its stipulated source lift contradict 3.2. No hypothesis about all target conditionals lifting occurs.

**R/F4. Proposition 3.4, p. 15. Yes. Q3.** Any common upper bound $k:X\rightharpoonup X+X$ satisfies $kc=i_1c$ and $kc'=i_0c'$, since the branch maps have restrictions $c,c'$. Taking restrictions gives $\bar k c=c$ and $\bar k c'=c'$. Thus $1=c\vee c'\le\bar k$ and $k$ is total. This proves the assertion for the stipulated join. Existence of one common upper bound already suffices to construct a conditional for this pair. The text does not claim that existence of all disjoint joins is necessary.

## B. Major weaknesses

None.

**R/F5. Di Paola–Heller, p. 15, §3.3. Q4.** The original definitions at pp. 597 and 601 give a dominical isotypical category and a total Turing parameter. The standing recursion-category assumption appears at p. 621. Definitions 6.1–6.2 (p. 612) give $fs=\bar s$ and $fsf=f$; $fs$ fixes $f$, and $vf=wf$ implies $vfs=wfs$. Definition 7.1 (p. 615) gives both stated coproduct conditions and explains why $c^+$ entails $r^+$. In Proposition 7.7(i)⇒(ii) (p. 617), the input domain is sent to the first summand and its complement to the second. For an ordered separator $(c,d)$ the input must therefore be **$d$**, the original $\varepsilon'$ at the foot of p. 625. Page 626 takes a total index for this reversed conditional. The original concludes by applying inverse-image preservation of binary joins (Proposition 7.2(iii), pp. 615–616) to obtain $g^*(c\vee d)=0$ and using totality to obtain $g^*1_X=1_X$. The manuscript states the resulting inseparability when $1_X\ne0_X$. Its alternative ending uses range agreement twice to give $(\operatorname{ran}g)(c\vee d)=0$, whence $g=0$ and $1_X=0$. The nonzero qualification matters: in the one-object one-arrow category the unique pair is separated by itself. The printed statement of 8.15 does not display that qualification. No attribution or proof defect in §3.3.

## C. Minor issues

No required edit. Knuth, Larrabee and Roberts, *Mathematical Writing*, Stanford CS1193, §1 items 5, 10–12, encourage explicit hypotheses and an explanation tying equations together. Their §4, p. 9, treats the placement of definitions as contextual. Here “first” and “second” are identified in the opening paragraph and the inequalities are reversed explicitly in 3.1. These facts meet the relevant reader need. Sections 15–16, pp. 32–35, and Knuth’s §17 handout, p. 36, informed the independent checks of formulas and attribution. No revision proposed.

## D. Cross-section consistency

**R/F6. Appendix C, pp. 98–101, and its use on p. 15.** In $\mathcal C_K$, domains are $K$-c.e. and graphs are restrictions of ordinary partial recursive functions. Pairing and copairing preserve this form. Relative enumeration of an image gives the range, with agreement inherited from partial functions. Specializing an ordinary extension and the oracle program for its domain separately uses two ordinary recursive index transformations, so the combined parameter is total ordinary recursive. This verifies the Turing property with equality of domains. The inclusion in partial functions preserves images, restrictions, zeros and coproducts and is faithful.

For $p(q)\simeq\varphi_{\pi_0(q)}(q)$, let $A$ be the even-output domain. Then $A$ is c.e. and $K$-decidable. Its complement is therefore $K$-c.e., so both partial identities are source morphisms. For any fixed $m$, $n\mapsto\langle h(n),m\rangle$ reduces $K$ to $A$, where $h(n)$ ignores its input and returns 0 when $\varphi_n(n)$ halts. Thus $A$ is nonrecursive. The actual diagonal domains intersect the even/odd output sets with the corresponding $K$-c.e. domain test and are separated by $A,A^c$. Every target conditional for $A^c,A$ is total, and its second-summand tag computes $1_A$; any lift would be total recursive. The tagged-identity conditional exists in the target. A source upper bound for its two restricted branches would be that same nonrecursive total function. This refutes deletion of the lift as a general theorem and any claim that faithfulness or target weak choice supplies a lift. It does not characterize every inseparable pair or make a lift necessary for every individual true conclusion.

The 2006 original, *Locally Connected Recursion Categories*, pp. 4–5, 7, 9–11, confirms the distinction. Theorem 4.1 asserts **source** inseparability for a weak Turing morphism, with $1_X\notin\ker F$ and a locally connected split target with weak choice. Here $\mathbf{Pfn}$ meets those target conditions: singleton domains test equality, partial identities split, and partial injections have sections on their images. The ordinary Turing parameter supplies the required weak parameter, and the identity is nonzero. The 2006 proof on p. 11 next asks for a source index of the target section transported by the inverse of the coproduct isomorphism. Such an index would require a source morphism for it. This example has none. The cover by $A,A^c$ gives a source separator, so it refutes the old conclusion itself.

In the later internal-theory comparison, the new range argument applies to the total composite $\widehat F(\theta g):FU\to\widehat F S$ because its source identity is nonzero. The model and numerical applications supply source conditionals or an explicit partial lift; the Miller application invokes the sufficient disjoint-join hypothesis. No drift in the tested uses.

## E. Acceptance conditions

None for Section 3. Explicit votes on mathematical soundness: 3.1 **yes**, 3.2 **yes**, 3.3 **yes**, 3.4 **yes**.

## F. Limits and verdict

No confirmed blocker or unresolved inference in the assigned scope. I did not certify all subsequent applications or the complete development of the historical papers. No Lean files or builds were used as mathematical evidence. The recommendation for Section 3 does not depend on unavailable material: **accept as submitted**.
