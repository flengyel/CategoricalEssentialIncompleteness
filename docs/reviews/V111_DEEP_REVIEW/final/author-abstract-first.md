# Sealed first editorial reading of the author-corrected version 111

The author-corrected frozen edition has no unresolved finding from this independent editorial reading.

Signed by independent reader one, model ID gpt-6.1-sol.
Sealed 2026-11-29T06:46:50+00:00.

## Frozen edition

The reviewed PDF is `build/v111-author-release/archive/manuscript/latex/main.pdf`, 112 pages, SHA-256 `d2cd11e13bbda199dd4b3f47a55106f6bdec65cd6ffc5dbbda49dc8fc9f03fc3`.

The reviewed source ZIP is `build/v111-deep-edits/manuscript/logical_consequence_v111_source.zip`, SHA-256 `dd9aea80a88513ed50d72aab708bcd5dccfc40667e0f99e05994ff69942a4bb9`. Every one of its 27 archived files matches the frozen extraction byte for byte. The aggregate SHA-256 of the 26 TeX files, sorted by relative path and concatenated as path bytes, NUL, content bytes, NUL, is `664f0e37ddbf44cc020ccaea0abcb6824d521fc12f6d5f3708bc4739d3898e5a`.

The comparison baseline is the previously read galley at `build/v111-lob-release/archive/manuscript/latex/main.pdf`, SHA-256 `26ccb6fd9a2c795e71b6d175fda5fdc36a15cd0c1bf22b514e3bd890bbc550a2`. The independent baseline report is `build/v111-lob-release/reader-one.md`, SHA-256 `962c33454717d76152e315d05361970d100bb59b39369a8cceb1ef0a64a5a4f3`.

## Accurate reading scope and independence

The original independent reading covered the entire 112-page manuscript, all sections and appendices, and every bibliography entry. Its targeted reconstructions included A.1, D.2, the diagonal comparison, the Preface qualification, the historical Löb transition, and Table 1 navigation. That assessment was recorded before access to earlier or later readers, correspondence, or Lean implementations. I have consulted no later reader for this filing.

For this edition I compared every archived source file against the baseline extraction and compared text and rendered pixels of every PDF page. Only after that verification did I adopt the previous reading for byte-identical source material. I reread the final abstract in full, the complete Shoenfield paragraph, the whole D.1/D.2 example sequence and surrounding observation, and the reflowed D.3/Appendix E transition. I read the page-text diffs through the end of the bibliography and visually inspected enlarged renders of pages 1, 9, and 106–112. I checked the contents changes and their PDF destinations. This was a fresh assessment of the changed passages, with the prior full reading retained for verified unchanged material.

This is an editorial reading with specified mathematical checks. It does not certify all proofs formally, all Lean correspondence, or every historical citation against a primary scan. Confidence is high in the source/page comparison and the targeted mathematical checks, and medium in the exhaustiveness of copyediting.

## Exhaustive differences

Exactly three of the 27 archived files differ from the baseline. There are no added or removed source files.

- `abstract.tex` changes the historical opening, removes the old contrast with beginning from a theory, and attributes the diagonal construction to Di Paola and Heller while describing the present comparison result.
- `sections/01-introduction.tex` makes the Shoenfield indexing convention explicit and changes the class-size formula to n+1.
- `appendices/d-faithful-family.tex` moves the standard-disjointness example from immediately after Proposition D.3 to the end of subsection D.2 and makes its backward reference to that proposition explicit.

The changed rendered pages are exactly 1, 3, 9, and 106–112. The other 102 page renders and extracted page texts match the baseline. Page 3 updates the contents entries for E.3 and E.5. The D.2 paragraph movement adds a line through its explicit reference and reflows the end of D.3, Appendix E, and bibliography across pages 106–112. Their source text is otherwise unchanged. All 47 bibliography entries remain present. The page 34 correction accepted in the previous filing remains intact.

The build log has no Overfull or Warning entry found by the check. The changed-page visual inspection found no clipping, overlap, missing material, or displaced footnote. The abstract fits comfortably on page 1.

## Entire final abstract

I read the abstract from its historical opening through the final three-point example as a continuous mathematical account. It first gives the motivation and construction, then states the inseparability/essential-incompleteness equivalence under consistency. It next identifies the comparison theorem and its role in producing diagonal inseparable pairs, before stating the strong-separation consequence. The free-theory universal property and adjunction then explain what the construction contributes beyond the diagonal pair. The theorem-object category and the three examples complete the account. These claims have discernible antecedents and agree with the manuscript's stated results.

The opening now credits Di Paola and Heller with defining recursion categories and seeking algebraization of generalized incompleteness. I rechecked their Definition 4.2 and the surrounding discussion on printed page 601 in the local primary article, together with the introductory motivation already checked in the original reading. This credit is correct. The body and Preface still explain Heller's later prodominical definition, so the historical opening does not misidentify the definition used throughout the monograph.

The phrase describing the comparison theorem attributes the diagonal construction to Di Paola and Heller while presenting the conditions supplied by the present theorem. The initial construction remains explicitly qualified by additional hypotheses and located in the restriction idempotent completion. The central equivalence is restricted to disjoint pairs generating consistent theories. The Smullyan sentence includes the computability of the instance-code map. The PA example retains its consistency assumption. The theorem-object equivalence retains further hypotheses. The final Miller and cosheaf examples have the stated constructions in Sections 9 and 10.

No sentence in the final abstract requires correction on this reading. It gives a coherent progression from historical purpose to construction, diagonal input, universal property, and examples.

## Shoenfield indexing, page 9

The paragraph explicitly says that indices start at zero and takes Phi_n to assert an equivalence class of size n+1. Every indexed sentence therefore concerns a positive class size, including the n=0 case. The revised convention avoids introducing an impossible empty equivalence class into the signed axioms. A positive-integer indexing can be shifted computably to this zero-based convention while preserving c.e. status, degree, inseparability, and the separator argument. The proof that a decidable extension supplies a separator remains correct. The following discussion on page 10 also uses n+1 class sizes, so the conventions are compatible.

This check establishes the mathematical correctness of the explicit reindexing and its local exposition. I attempted to reopen the primary Shoenfield article through DOI, JSTOR PDF, and Cambridge routes. The full article was not retrievable in this pass. I do not claim a fresh primary-scan verification of its original indexing. The explicit convention in the manuscript makes its present indexing unambiguous.

## D.1 and D.2 examples, page 106

Proposition D.3 remains in subsection D.1. It assumes PA consistency and defines G as the Sigma_1 sentence asserting a PA-proof of contradiction. Consistency makes G false in the standard model, and the second incompleteness theorem makes PA+G consistent. Multiplying the two diagonal predicates by G gives PA-provably disjoint predicates with empty standard domains. Their images in the PA+G quotient recover the inseparable diagonal pair. Since the quotient preserves complements and order, a source separator would contradict that inseparability. The example is correct and remains appropriately placed after the theory-extension construction used in its proof.

The standard-disjointness example now follows the provability-of-numeral-instances observation in D.2. It explicitly refers back to G in the proof of Proposition D.3. For A(x)=G and B(x)=(x=x), the standard domains are empty and all natural numbers. PA-provable disjointness would be the consistency sentence not provable in PA. Thus standard interpretation fails to reflect disjointness. The final sentence refers back to Proposition D.3 to establish the stronger separability distinction even with source-provable disjointness. These are correct, distinct failures. The cross-reference resolves to Proposition D.3 on the same page.

The intervening E_T observation still concerns provability of standard numeral instances and its faithful interpretation over all models of T. It makes no identification with the ordinary standard truth set. The moved paragraph is compatible with that distinction and its backward antecedent is explicit. Neither example has been removed or merged into a mathematically different claim.

The D.3 argument now finishes in the first three lines of page 107 before Appendix E starts. Its sentence carries correctly across the page break. The reflow creates no mathematical or referential ambiguity.

## Navigation and retained checks

The PDF has 780 internal links and 66 URI links. Every internal destination page is inside the 112-page file. The extra internal link is the new explicit reference to Proposition D.3. Contents entries for E.3 and E.5 correctly reach their new starts on pages 108 and 109. The Table 1 links still reach their intended theorem, lemma, proposition, section, and Appendix A.1 destinations. Bibliography links now reach the reflowed entries on pages 110–112.

The unchanged A.1 sequential-colimit sufficient condition, historical Löb transition on pages 10–11, Preface qualification on page 4, and Table 1 layout on page 8 retain the assessments in the original independent report. Their source files and rendered pages are verified unchanged from the previously read galley.

## First-reader verdict

Accept at the editorial level. No required correction emerged from the complete changed-passage reading, mathematical checks, source verification, and whole-galley page comparison. The primary-scan limitation for the new Shoenfield indexing check is recorded above. It does not undermine the correctness of the explicit mathematical reindexing.

Signed, independent reader one, gpt-6.1-sol.
Sealed 2026-11-29T06:46:50+00:00.
