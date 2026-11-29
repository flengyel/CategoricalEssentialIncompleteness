# Sixth mathematical and writing review of manuscript v111

The nine corrections from the fifth review are in the [active manuscript](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/a4a9903398da0333c08ebb604e10f059c9ee395b/manuscript/logical_consequence_and_essential_incompleteness_v111.pdf). This review identified eight further edits. The principal issue is the scope of the last assertion of Theorem 5.3. Its proof uses a point of the theorem object of each extension. The preceding hypothesis on a logical theorem provides that point. The author should retain that hypothesis in reading and citing the assertion. In Lemma 6.8 the proposed revision gives the witnesses establishing that the tree predicate is $\Sigma_1$. In Theorem 8.6 the revised argument dispenses with an application of first-order completeness.

The mathematical readers reconstructed all 79 numbered proofs under their stated hypotheses. They identified no false numbered conclusion under the readings specified below. The [proof index](proof-index.md) gives the printed number, page, source and individual referee calculation for every proof and lists the three numbered definitions separately. The [outline](outline.md) follows the manuscript in reading order. These findings establish neither publication readiness nor completion of the Lean verification.

## Applied corrections

Manuscript commit `a4a9903398da0333c08ebb604e10f059c9ee395b` incorporates all nine fifth-round corrections, including the composition of generated direct images, the distinctions between fullness and faithfulness and between disjointness and pullback stability, and the uniform semidecision of lists. Independent builds from the active sources and the source archive reproduced the same 109-page PDF as the preceding trial. All seven abstract representations agree. The 26 Lean targets and two other GitHub source targets in Appendix E match the baseline, including its two intentional citations to registered v3. The author-side candidate metadata selects the fixed edition branch `cei-manuscript-v111-language5-20261129`. [Fifth review](../V111_MATHEMATICAL_LANGUAGE_FIFTH/README.md) · [Applied galley](../V111_MATHEMATICAL_LANGUAGE_FIFTH/galley.json) · [Candidate correspondence](../../CODEX_MANUSCRIPT_V111_HANDOFF.md)

## New findings on the active edition

The edits in this table are in the separate [tested patch](suggested-edits.patch). The active edition contains the preceding round's corrections. The pages refer to the active edition.

| Passage | Finding and tested correction |
| --- | --- |
| Theorem 4.4, proof, p. 19 | “Extensivity” could refer to the coproducts in the ambient category or to the inequality $A\leq\operatorname{Gen}(A)$. Pullback gives $\operatorname{Gen}(\operatorname{Gen}(A))\leq\operatorname{Gen}(A)$, and axiom introduction gives its reverse. The proof of the reflection then uses $A\leq\operatorname{Gen}(A)$ a second time. |
| Theorem 4.7, proof, p. 24 | The naturality equation composes $\Sigma_{\mathrm{FO}}(k)$ with theory morphisms. Verify its type. For a morphism of pairs $k:X'\to X$, the positive bound is $a'\leq k^*a\leq(\theta_X k)^*T_{a,b}$. The negative bound has $b',b$ on the left and the inverse image of $\nu_X^*T_{a,b}$ on the right. The characterization of translations by these two inequalities has already been proved. |
| Theorem 5.3, statement, p. 29 | A new conditional after the display leaves the scope of the previous hypothesis unclear. The last conclusion uses a point $1\to U$ to evaluate in the slice over each extension $u:U\hookrightarrow S$. The trial explicitly carries forward the hypothesis on $\lambda$. A point of the original $T$ would also suffice by composition with $T\to U$. The proof gives no unconditional converse for an unpointed base. |
| Lemma 6.8, proof, p. 41 | The tests of the rules use the conclusions assigned to the premise nodes. Quantify over one sequence of conclusions in traversal order, verify the ordered premise tuple and conclusion for each rule, and collect the computational witnesses with Lemma 6.4. The empty tuple for a nullary rule has code zero. The final entry is the root conclusion. |
| After Proposition 8.5, p. 55 | The same $w$ denotes an isomorphism with the derivation object and a numerical output in the next display. Rename the isomorphism $b$ in its definition and in $J(\gamma_c)=v^{-1}cb$. |
| Theorem 8.6, proof, p. 56 | A model obtained by completeness was used solely to exclude a proof of both a sentence and its negation. Proposition 8.5 identifies the fiber at the standard index $e$. Section 8.1 identifies the standard codes in that fiber with ordinary finite derivations. Consistency of $\Gamma_e$ now gives disjointness directly. |
| Appendix A.1, lists imply initial derivation algebras, p. 83 | Replace “the accumulator” and “the old expansion” with a map $E$ from lists of derivation paths to paths with source the empty list. Identify its codomain by pullback. If a generating edge $e$ acts on $w$ with result $w'$, then $E(w')=eE(w)$. This equation gives uniqueness after iteration and evaluation on singleton lists. |
| Appendix A.1, syntax implies lists, pp. 83–84 | Replace “letter tag” with the two injections of $1+A$ and the two components of the recognizing fold. The first component sends the letter constructor to the $A$ summand and every other constructor to the $1$ summand. Testing this summand requires no decidable equality on $A$. |

The review retained “oracle program”. Section 9 fixes one index across every binary name of the Miller sequence. Replacing it by a single execution would lose that quantifier. “Tree”, “root”, “path”, “fold” and “fiber” have defined meanings in the respective proofs. The alternative phrasing of the abstract is optional. Its present sentence-assignment condition agrees with the signed inequalities of Theorem 4.7. No abstract amendment is included in the trial.

## Proof coverage and limits

| Assignment | Results and record |
| --- | --- |
| Sections 1–5 and Appendix A | [20 numbered proofs, three definitions, and the unnumbered categorical arguments](m-proofs.md). A second reader separately reconstructed the unit and counit in Theorem 4.7, both implications of Corollary 4.8, finite-support consistency and both directions of the list criterion. [Second reading](core-second.md) |
| Sections 6–8 and Appendix D | [31 numbered proofs and the unnumbered arithmetic comparisons](n-proofs.md). These include the PA disjointness proof, the failure of separability reflection even for two empty standard domains, and the order of the quantifiers on the uniform choice of independent sentences. |
| Sections 9–10 and Appendices B–C | [28 numbered proofs](k-proofs.md). The reader checked the compact-fiber search, the index-specific Miller property, the numerical diagonal arguments at the endpoints, and the exclusion of every lift with the specified summand inverse images in Appendix C. [Model findings and source checks](k-findings.md) |
| Whole manuscript and Appendix E | [Writing review](w-initial.md) and [independent mathematical cross-checks](w-crosschecks.md). These include the comparisons with the stated Lean declarations and the distinction between an inseparable pair in the category and the image of that pair under an evaluation functor. |
| Historical comparison and additional arguments | [Additional checks](independent-comparisons.md) cover Theorem 5.2, Lemmas 7.7–7.8, Maietti's hypotheses for the path construction, and the original statement and proof of Lengyel (2006), Theorem 4.1. |

The review uses external results identified in the individual records. Reading where the manuscript applies Łoś's theorem, Gödel's second incompleteness theorem, or the Miller fixed-point result does not supply new proofs of those theorems. The source checks include the primary texts of Di Paola–Heller, Montagna, Maietti, Bauer–Hanson and Lengyel at the cited steps. Earlier historical comparisons were not all reauthenticated.

The general construction of initial algebras from lists and the converse from the special syntax remain open in Lean. So do the general finite-support truth-table argument of Proposition 4.9 and the precise comparison of the recursively paired tree codes of Lemma 6.8 with the Lean postfix codes. The v111 WSL2 replay, formal audits and Comparator preflight remain suspended. The registered v3 proof was not modified. [Current correspondence and handoff](../../CODEX_MANUSCRIPT_V111_HANDOFF.md#formalization-status)

## Trial and referee reports

The trial has 109 pages. Its change to the text of Theorem 5.3 makes the scope of $\lambda$ explicit. The other 81 numbered statement and definition bodies match the active source byte for byte. All 172 labels retain their numbers and pages. All 89 bookmarks, 47 cited bibliography entries, 797 internal links and 72 external links are present. The final build has no undefined references, citation warnings or overfull boxes. One underfull line in the bibliography is present in both editions. The patch reconstructs the compiled sources. [Source and build comparison](trial-check.json) · [Independent mathematical check](trial-math.md) · [Writing and galley check](trial-writing.md)

| Referee | Independent filing | Challenges | Dispositions | Replies |
| --- | --- | --- | --- | --- |
| M, categorical arguments | [Report](m-initial.md) | [Challenges](m-challenges.md) | [Dispositions](m-dispositions.md) | [Replies](m-replies.md) |
| N, arithmetic and interpretations | [Report](n-initial.md) | [Challenges](n-challenges.md) | [Dispositions](n-dispositions.md) | [Replies](n-replies.md) |
| W, mathematical writing | [Report](w-initial.md) | [Challenges](w-challenges.md) | [Dispositions](w-dispositions.md) | [Replies](w-replies.md) |

All three voting referees found that the eight edits preserve the intended mathematical content. Their reciprocal examination distinguished the point actually used in Theorem 5.3 from the sufficient common-theorem hypothesis, and the fiber identification of Proposition 8.5 from the standard-derivation identification in §8.1. The latter distinction led to an additional reference in Theorem 8.6. [Assignments](assignment.md) · [Decisions](synthesis.md) · [Frozen edition hashes](SHA256SUMS) · [Random draw](draw.json) · [Independent answer](spot.md)
