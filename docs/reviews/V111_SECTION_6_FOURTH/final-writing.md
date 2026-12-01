# Final writing disposition for Section 6

Accept all nine numbered results in the integrated source. Both initial writing findings are resolved. No further change is required.

I checked the two actual files in `appendix-review/manuscript/latex/sections` against the requested SHA-256 digests, compared them with the frozen sources, and read the changed passages in context.

| Result | Disposition |
|---|---|
| Lemma 6.1 | The pair defining a trace now identifies both of its components. The PA evaluation, specialization and composition equations retain their original argument order. |
| Lemma 6.2 | The PA selector claims and the stronger equivalence under functionality in T remain distinct. The preceding paragraph correctly derives both unit laws from support equation (6), resolving writing/F2. |
| Lemma 6.3 | The graph conditions still present the split total maps, and existential projection still computes their regular images. The surrounding argument names the domain of each projected pairing and both inclusions of the coproduct. |
| Lemma 6.4 | The finite-witness argument applies to the disjunction over the finite set of constructor tags, whether or not their numerical values are consecutive. |
| Proposition 6.5 | A successful scan from the empty stack to a singleton specifies a word's sort. The prescribed suffix fixes the ordered arguments, while processing an argument from any preceding stack leaves that stack intact. Malformed records and an incorrect suffix are rejected. Signature membership is checked separately. |
| Proposition 6.6 | The evaluation graph explicitly includes both its parameter predicate and the predicate for the input list. The right-to-left fold remains in the parameter fiber. |
| Proposition 6.7 | The occurrence-based free-for condition has the correct binder scope. At a binder matching the variable being replaced the first disjunct suffices, whatever happened in the body. At a distinct binder both the body condition and the local capture test apply. Failure is complemented relative to the triple carrier. |
| Lemma 6.8 | The statement explicitly defines the categories for any extension of PA. The proofs of predicate representation and parameterized lists need no consistency assumption. In the inconsistent case every typed hom-set in the quotient is a singleton, so the broader scope also passes this boundary test. |
| Theorem 6.9 | The final assertion locates the inclusion represented by \(t_A\) in \(\mathcal B_T\) and identifies its source as \((\omega,t_A)\) and target as the sentence object. Its totality in the split category follows from its source idempotent, and its target support follows from \(t_A\le [\operatorname{Sent}]_T\). This resolves writing/F1. |

Verified digests are `32fe34a26edbd34f7094aa9c5c4c5c440b5241c38924f87f3e03232da1f8567d` for `05-syntactic-recursion-category.tex` and `993a661230e5131e42cb0e708898772decc002f9807ccd8a3d3a7231fcab8e6f` for `05a-internal-syntax.tex`. I made no tracked edits. This final check concerns the LaTeX source; compilation was not part of this filing.
