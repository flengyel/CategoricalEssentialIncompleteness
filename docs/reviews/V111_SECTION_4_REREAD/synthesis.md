# Findings and dispositions

The question about the hypotheses was asked against v111 at `3819ddeb306254503d272ebbe2980978b784baa9`. Three independent readings yielded unanimous answers to both questions. Each reader found all nine results sound and favored defining the regular locos in the body. Their first reports assess the submitted finite-table proof. Two additional readers then reconstructed the proposed replacement from the same manuscript. [Frozen inputs](SHA256SUMS) · [Assignment and voting rules](assignment.md) · [First edition](../V111_SECTION_4/README.md)

| Reader | Initial reading | Reciprocal reading | Revised manuscript |
|---|---|---|---|
| M, categorical algebra | [M/F1–F10](m-initial.md) | [Replies](m-replies.md) | [M/V1–V6](m-candidate.md) |
| R, logic and recursion | [R-01–10](r-initial.md) | [Replies](r-replies.md) | [R-CAND-1–3](r-candidate.md) |
| W, mathematical writing | [W-41–49, D1–3, E1](w-initial.md) | [Replies](w-replies.md) | [W-CAND-1–2](w-candidate.md) |

### Disposition by result

| Result | Conclusion of the second reading |
|---|---|
| 4.1 | The range proof tests every target restriction idempotent. A regular locos suffices to construct the algebras. For a fixed presentation the argument uses the algebras supplied as hypotheses. |
| 4.2–4.3 | The range argument in 4.2 and the inverse-image preservation of binary joins in 4.3 serve different steps. Properness of a subobject provides a failure of factorization of the identity. The example of a group action explains why every global element can still factor through it. |
| 4.4–4.5 | Leastness of deductive closure gives the reflection. Taking an image first gives the adjunction on the slice. Pullback along the rule witnesses and generation give the translation adjunction. |
| 4.6 | The downward composites agree. One equality has the order of subobjects as its source, the other the slice category. The comparison in the other direction is a natural transformation. A right adjoint on the orders needs the additional hypothesis in the proposition. |
| 4.7 | An arbitrary assignment of predicate indices extends uniquely to syntax. The two signed bounds characterize those extensions which are morphisms of theories. Agreement on the atom constructor is an equality of morphisms. For a regular locos and a variable object with decidable equality, taking the partial-map category on all monomorphisms gives the stated restriction-category setting. |
| 4.8 | Pullback of the complementary theorem and refutation subobjects gives a separator. Conversely, a separator gives a Boolean valuation whose true sentence fiber is a complete consistent extension. The substitution argument verifies the seven schemes. |
| 4.9 | The original finite-table proof is valid. The shorter proof in A.7 applies induction with a variable list of indices. Each derivation determines both support lists before the valuation is chosen. Soundness holds for every compatible valuation list on the same parameter. Two pullbacks of the regular-epimorphic cover of the theorem subobject supply the derivations used to prove consistency. |

### Definition, sources and strength

The full total-category hypotheses were already stated in §1.1 and Theorem 4.7. The name previously appeared in Appendix A.1. The revised §1.1 defines both a locos and a regular locos, §4.1 uses the name conditionally, and §4.6 uses it for the free construction. Decidable equality on the variable object, partial inverses in the given split restriction category, and the separate decidable equality on the atom object in 4.9 remain explicit. Maietti supplies locality, free internal categories and the extension of graph actions. Appendix A.1 proves that the paths with designated endpoints give the initial algebra for the specified premise and conclusion morphisms. Its converse recovers lists from the parameter-stable syntax for signatures with nullary predicate object $1+A$. [Primary-source findings](source-note.md)

W-C1 settled the placement of the definitions in §1.1. W-C2 settled the reference back to §1.1 in Theorem 4.7. R-C1 corrected the domain of the second equality in M's account of 4.6. M/V6 withdrew a proposed change to the Appendix E.3 source anchor after verifying the commit named by that link. Both original votes of all three readers stand, all exchanges received replies, and there was no silence penalty.

### Replacement proof and additional readings

The [main draw](draw.json) selected question 10 from ten preannounced questions once the first filings were complete. The [supplement](supplement-assignment.md) asked a single question about the new proof. Its two independent reconstructions discuss stability of the actual derivation algebra, soundness at a common list parameter, and descent from the common cover. The [supplementary draw](supplement-draw.json) had that one question as its entire population. The independent verifier passed both checks. [First reconstruction](slice-check-1.md) · [Second reconstruction](slice-check-2.md) · [Spot verification](spot.md)

A proof keeping only positive supports also establishes the consistency assertion, using valuations indexed by lists in the positive subobject. The adopted two-support proof establishes soundness for every list in the atom object that satisfies the signed axioms actually used. The enumeration of formula occurrences and subsequences previously used to express a universal test on *arbitrary* triples of a formula and two supports is no longer needed. The rules of the logic and the statements of 4.1–4.9 are the same.

A separate reading identified two uses of “label” in the previous text, the indices at every atom occurrence in a formula and the indices at signed nonlogical axiom leaves. Only the latter are used in the new proof. Another independent reading checked the categorical arguments after this distinction was made explicit. [Predicate indices](label-note.md) · [Foundations review and resulting edits](foundations.md)

The revised edition is a manuscript result. The general construction of parameter-stable algebras from lists and the generic finite-support soundness proof have outstanding Lean obligations. The manuscript-only receipt records the build and artifact checks. [Galley](galley-applied.json) · [Verification receipt](../../V111_MANUSCRIPT_VERIFICATION.json)
