# M1 · Final source check, 29 November 2026

**Approve the checked manuscript changes.** I compared the five revised TeX files in the working manuscript against the frozen source at `727a6d50` (snapshot manifest `64df98d41d972baf80c1881c4ad2619e6ebd10ba3e401d88b0e9eba7d1098fe4`). This is a check of the author’s ensuing edits, separate from the independent vote on the frozen manuscript.

- **Section 6.** The syntax word contains the argument words in constructor order followed by its constructor record. An implication encodes its antecedent before its consequent; the universal-quantifier entry carries the bound variable and has one recursive argument. Lemma 6.8 now identifies each numerical input to the node constructor as the code of a derivation of the corresponding premise. Ordered recursive processing finishes each entire premise derivation before the next and ends with the final rule application. The projections, left-to-right tuple recoding, nullary test, stack reconstruction and grafting equation are preserved.
- **Sections 8–10.** The numerical counterpart now applies the rule to the last ordered derivations. The Miller proof uses the same order and preserves rule labels. The cosheaf proposition records the atom label at the nullary step, so distinct atoms give distinct one-edge paths even though they use the same constructor operation. Entrywise relabeling still takes one path to the relabeled path. Modus ponens uses the derivation of the antecedent followed by the derivation of the implication.
- **Appendix A.1.** The checked TeX agrees byte-for-byte with the frozen file. Its construction with arbitrary target stack and its converse based on parameter-stable syntax continue to supply the same conclusions.
- **Appendix E.** The opening correctly distinguishes the all-atom family and initial derivation algebras in the Lean inputs from the two generic list implications proved on paper. The source definition of `NullaryPresentations` quantifies separately over the atom object and axiom subobject. E.3 distinguishes the general single-derivation soundness premise from the arithmetic argument and distinguishes ordered words from recursively paired nodes; the status file records the absence of a Lean check of the printed reassociation and representation comparison. E.4's complementary output conditions force totality and make the summand tag decide the separator irrespective of the values within the summands. E.5 requires a point for evaluation, gives a sufficient source for that point, and states the converse construction for all parameter objects. E.7 distinguishes the manuscript's list criterion from the formal, concrete construction. The statements cited support these distinctions on inspection.

I checked the two follow-up corrections in the actual source. No mathematical objection remains to this patch. I did not run Lean, Lake or Comparator, compile the revised TeX, or verify a registry run. The abstract and Appendix A were unchanged in this comparison. The entire reciprocal exchange with W1 and M2 has concluded for M1, including M1/C4.

SHA-256 identifiers for the five checked working files, in order of basename:

| File | SHA-256 |
|---|---|
| 04-miller-sequences.tex | 578c2eea209634aaf5c2805b8580d18512f30a70c29328f3eb65ca6f7c71d18a |
| 05a-internal-syntax.tex | 26e2f774fc18d02f45d1376e381c1e2e933eb3de5ee44909fe503e2f5d23bcf0 |
| 08c-numerical-realization.tex | 7c56c7d1c651ad6d6d6c8dee9071307a10658796be50aa5436d675a9e8043110 |
| 09-three-point-space.tex | b5ca8ce720ca3eeb329c0d5cc084c8437e763e88f5461bed6f7e466e2b6038ae |
| e-reading-lean-proofs.tex | 6d11941ba81233c8b230d147488c2a6d834e299614e89e57d0de196b22ca2e98 |
