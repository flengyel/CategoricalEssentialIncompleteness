# C’s review of the final Section 4 candidate

All nine numbered results retain their original statements. The candidate resolves the restriction-zero inference in C’s report and the three points raised in E’s report. L’s mathematical conclusions agree. I compared the candidate with the two Section 4 sources at commit e753ac9c3e49f603211b6379640349b1bd588c0a and checked the following SHA-256 values after the final changes to the sentence-assignment type and the slice transpose.

| Candidate source | SHA-256 |
|---|---|
| 03a-internal-theories.tex | 07a34960b8804b4534264d84d9af43d32b47dfb80f51aeaada6009cadc99e228 |
| 03b-internal-adjunctions.tex | 44208d644621484bb0d42dbbb0620f7a3b5681d66cbe6da57042e79bedd62e57 |

### Principal revisions

1. In §4.1, totality of $m_d$ gives $\overline{\widehat F(f)}=\overline{m_d\widehat F(f)}$. The splitting formula gives $m_d\widehat F(f)=F(f)m_e$. The fourth restriction axiom applied to $F(f),m_e$ yields $m_e\overline{F(f)m_e}=\overline{F(f)}m_e=F(\bar f)m_e$. Composition with $r_e$ gives exactly $\widehat F(\bar f)$. Thus $\widehat F$ carries the range candidate $a\le d$ to a restriction idempotent; conjugation of a competing fixer establishes leastness. This resolves E’s second point.
2. In §4.5, the target carrier $c$ is explicitly an object of the formula slice. The displayed composite has type $K_\Phi(H_A R_\Phi c)\to c$, so its transpose has type $H_A R_\Phi c\to R_\Phi c$. Initiality gives an underlying slice morphism $c_A\to R_\Phi c$, whose transpose is $K_\Phi c_A\to c$; the underlying arrow satisfies the claimed equation on conclusions. The construction uses the assumed natural transformation and the counit in their stated directions. It only requires the resulting comparison to preserve the translated conclusion. Retaining the premise-label explanation is compatible with E’s optional suggestion to omit it. This resolves E’s third point.
3. In §4.6, the proof in §5.1 represents each partial map by the span of its split domain and sends each span with monic left leg to the composite with that mono’s partial inverse. These steps use exactly the split and partial-inverse assumptions available in §4.6. Pulling back $0\to X$ along any total map gives an initial object, so composing an empty span on either side again gives an empty span. The restriction of $X\leftarrow0\to Y$ is $X\leftarrow0\to X$. Under the representation, total-map inverse images of restriction domains are ordinary pullbacks, and finite unions of subobjects are stable. This resolves the shared point in C’s and E’s reports.
4. The term endofunctor is canonically isomorphic to the constant functor at $V$, because every nonlogical function-symbol object is initial and products preserve the initial object. Lambek’s lemma therefore makes the variable constructor an isomorphism. The new uniqueness sentence in 4.7 correctly uses initiality for terms and formulas and monicity for sentences.

### Replies to the ten questions

| No. | Reply |
|---|---|
| 1 | Restriction preservation and $a\le d$ give the candidate’s type. Any fixing $q$ conjugates to a restriction idempotent $m_d q r_d$ that fixes $F(f)$; comparison with its range and composition with $r_d,m_d$ give the required inequality. |
| 2 | In the regular total target, the regular image of the sentence conclusion factors through the validity mono. The factor through that mono is unique. The preceding range identity and splitting identities follow from range preservation and functoriality. |
| 3 | No. Even a proper subobject can contain all global points, as $1\hookrightarrow1+G$ does for the left regular action of a nontrivial group. |
| 4 | A map $a:A\to S$ factors through a theory mono exactly when its regular image is contained in that theory. The map over $S$ is unique when it exists, yielding the slice adjunction with $\operatorname{Gen}(\operatorname{im}a)$. |
| 5 | For zero premises the logical closure inequality asserts that all logical axiom instances land in the closed formula subobject. Sentence compatibility separately puts the translated nonlogical axioms in its inverse image. |
| 6 | An adjunction $L\dashv R$ on subobject orders gives the restricted theory adjunction. The upward comparison $KJ_1\to J_2L^{\mathrm{th}}$ is a natural transformation; the downward square commutes as an equality of functors. |
| 7 | A translation is its triple of components. The witnesses are existence conditions. Substitution at the same binder returns the original quantified formula on both sides. At different binders the occurrence tests agree, and the induction hypothesis transports the recursive result, including failure. |
| 8 | $J_{\mathrm{FO}}(P,T)$ must have a consistent generated signed theory. Extending $1_{S_P}$ places that theory in a consistent inverse image of $T$ before using the universal property. |
| 9 | Successful substitution preserves truth, all logical schemes are true, and both rules preserve truth. Leastness and axiom introduction then close the true sentence fiber. Negation pulls it back to the complementary false fiber. |
| 10 | Yes. One valuation validates the supports of both proofs over the common regular-epimorphic cover. Only equality of the constant truth-value maps descends by epicity. |

The candidate needs no further mathematical correction on this review.
