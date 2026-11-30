# W · Review of the applied Section 4 changes

The revised text separates the enumeration axiom from the reducing assignment, identifies the declared source categories, and distinguishes logical assignments from theory morphisms. The published Maietti link replaces the version missing the cited regular-locos qualification. W/F1–4 are satisfied. The direction of commutation precedes the diagram. The construction of the translation quantifies over every label object before it is used to establish the right adjoint's codomain.

I read the working-tree diff against the frozen v111 commit, including the added join and common-cover arguments. The restriction idempotents are named before passing to subobjects in the split case. The initiality assumption for the converse construction of lists is now explicit. The positive and negative generator conditions retain their direction, and the proof of 4.8 uses only stable regular images and coproducts to transport their join.

Two local wording refinements remain in the applied diff of 03:53 UTC.

- **W/A1, on W/F5, §4.6 before Theorem 4.7.** In Voutsadakis, the assignment is a morphism of hierarchies of sets, hence respects the finite variable contexts. An assignment that sends a symbol available in an empty context to a formula with a free variable does not qualify. Write “an assignment of formulas to relation symbols that respects the finite variable contexts extends by substitution to all formulas.” The following sentence on the signed axioms is accurate. [Voutsadakis, Definitions 1 and 3](https://www.voutsadakis.com/RESEARCH/PUBLISHED/fol.pdf).
- **W/A2, final paragraph of Proposition 4.9.** “These injections” follows “its two constant morphisms.” The latter have the common cover as source and factor through the two coproduct injections from the terminal object. Replace “Since these injections are disjoint” by “Since the coproduct injections \(\mathbf t,\mathbf f:1\to\Two\) are disjoint”. Equality of the composites then supplies a map into their initial pullback. Strictness proves the common cover is initial, and its regular epimorphism onto the intersection proves the intersection initial.

Neither point changes a mathematical conclusion. This was a check of the actual TeX diff. I did not modify the manuscript.

## Final disposition · 30 November 2026, 03:55 UTC

**W/A1 closed; W/F5 satisfied.** I checked lines 401–406 of the revised `03b-internal-adjunctions.tex`. The source attribution explicitly requires preservation of the finite variable contexts. The adjacent sentence correctly makes the signed axiom condition a condition on a translation of theories.

**W/A2 closed.** I checked lines 629–637. The two equal constant maps have the common cover as source; the disjoint coproduct injections are explicitly typed from the terminal object. The deduction that the cover and its regular image are initial follows.

**Final writing verdict: accept Section 4 as revised.** All W findings and both subsequent refinements are resolved.
