# W1 · Read-through of the revised source

The revised text distinguishes a constructor's immediate arguments from the derivations of an inference rule's premises and gives the order needed to reconstruct a derivation. I recommend accepting the five revised manuscript files. The original **No** vote on a mathematical gap in the three compressed proofs stands.

| Passage | Result of rereading the final text against the frozen v111 source |
|---|---|
| §§6.2–6.4 | The implication example puts the antecedent before the consequent. Quantification treats its body as the single recursive argument and records the bound variable separately. Lemma 6.8 distinguishes the code of a premise derivation from the code of its conclusion, specifies the order in which to process premise derivations and retains the rule label and numerical reassociation. The inverse still recovers the ordered premise derivations. |
| §§8.4 and 9.3 | The numerical argument uses the encoded rule label and the last $n$ completed derivations in their given order. The Miller example retains the argument order for constructors and specifies that for an inference rule the arguments are premise derivations. The conclusion and label preservation needed by the comparisons remain explicit. |
| §10.3 | Proposition 10.2 explicitly retains the atom label, so distinct atoms with different labels give distinct paths. The adjacent modus ponens example takes derivations concluding $\alpha$ and $\alpha\Rightarrow\beta$ in that order. Proposition 10.3 uses the same ordered recursion for rule applications. |
| Appendix E | E.1 distinguishes the assumed presentation data in the cited formal source from A.1's construction of them and its converse. E.3 distinguishes the general single-derivation soundness hypothesis, its arithmetic instance, and the two derivation encodings. E.4 allows arbitrary values within either output summand: their inverse images cover the domain, and the chosen summand decides membership. E.5 explicitly chooses a point for evaluation and allows every parameter object for the constant-family implication. E.7 distinguishes the list proof of Lemma 9.6 from the formal construction on numerical codes. E.2 and E.6 continue to identify the same mathematical statements. |

No uses of “child,” “children,” or “parent” occur in the final manuscript TeX as whole words. Existing mathematical terms such as “root,” “node” and “subtree” continue to denote parts of the explicitly given finite ordered trees. The public-entry description and arXiv abstract reproduce the authoritative mathematical prose; the optional signed-generator wording was not imposed. I compared the abstract with its two plain-text forms and the parsed YAML description. At the time of reading the local Palomar text file ended with one additional line terminator.

The check concerned source, including static inspection of the cited declarations for the hypotheses and proof routes described in E. It does not assert a new Lean or Comparator result. PDF compilation and final pagination were outside this read-through. Source SHA-256 values at verification:

| File | SHA-256 |
|---|---|
| sections/05a-internal-syntax.tex | 26e2f774fc18d02f45d1376e381c1e2e933eb3de5ee44909fe503e2f5d23bcf0 |
| sections/08c-numerical-realization.tex | 7c56c7d1c651ad6d6d6c8dee9071307a10658796be50aa5436d675a9e8043110 |
| sections/04-miller-sequences.tex | 578c2eea209634aaf5c2805b8580d18512f30a70c29328f3eb65ca6f7c71d18a |
| sections/09-three-point-space.tex | b5ca8ce720ca3eeb329c0d5cc084c8437e763e88f5461bed6f7e466e2b6038ae |
| appendices/e-reading-lean-proofs.tex | 6d11941ba81233c8b230d147488c2a6d834e299614e89e57d0de196b22ca2e98 |
