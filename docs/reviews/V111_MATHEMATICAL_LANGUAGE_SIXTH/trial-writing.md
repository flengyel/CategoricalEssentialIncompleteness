# Final writing and galley assessment of the eight proposed changes

I recommend all eight edits in the trial based on manuscript commit `a4a9903398da0333c08ebb604e10f059c9ee395b`. I compared the changes with their surrounding proofs and inspected the revised PDF. For theorem scope, first use of variables, and reuse of notation, I consulted §1, points 5, 11 and 14, in Knuth, Larrabee and Roberts, [*Mathematical Writing*](https://www-cs-faculty.stanford.edu/~knuth/papers/cs1193.pdf).

| Printed page | Change and reading |
| --- | --- |
| 19–20 | In Theorem 4.4 the two inequalities establishing idempotence now identify the distinct uses of pullback and axiom introduction. The converse in the following equivalence uses its displayed premise. The last sentence continues grammatically on p. 20. |
| 24–25 | In Theorem 4.7 the two signed inequalities have common source in the primed object and the correct inverse images. They establish that the extension used in the naturality equation is a theory morphism. The continuation on p. 25 identifies the object in the comma category. |
| 29 | The final conclusion of Theorem 5.3 explicitly retains the hypothesis that the logical theorem $\lambda$ factors through every consistent internal sentence theory. Its earlier unconditional assertions keep their original scope. This is the one numbered statement whose wording changes. |
| 41 | In Lemma 6.8 the assigned conclusion code at a node, the ordered tuple at its premises, and the root entry of the sequence each have a specified role in the formula for $P(d)$. In the first trial I flagged the introductory clause “Every tree has a root.” The final PDF states directly that the last entry of the sequence is the conclusion code assigned to the root. It retains the nullary tuple $0$ and cites Lemma 6.4 for the witnesses. |
| 55 | The letter $b$ denotes the isomorphism $J(P_0)\to D^S$. The variable $w$ remains the output in the graph of the program representing $\gamma_c$. The composite has the stated source and target. |
| 56 | The proof now identifies, for the fixed consistent $\Gamma_e$, provability of the sentence and its negation with the two predicates on standard codes. Section 8.1 identifies the standard codes of finite derivations, and Proposition 8.5 identifies their fiber image. These references support the direct disjointness argument. |
| 83 | The uniqueness argument in Appendix A.1 defines the object $Z$ of paths starting at the empty list and the map $E$ before using them. In $E(w')=eE(w)$ the endpoint of $E(w)$ is the source of the edge $e$. |
| 83–84 | The two fold components have names and types. The coproduct injections specify which formulas the first component identifies as letters. The condition on implication and its tail continues onto p. 84 without loss of its conjunct or its variable. |

The source comparison found eight hunks in six TeX files. The final PDF has 109 pages, 82 numbered statements and definitions, 172 labels, 89 bookmarks, 388 named destinations, 47 cited bibliography entries, 797 internal links and 72 external link annotations. All 172 label numbers and page locations match the fixed manuscript. The other 81 numbered statements and definitions are byte-identical. No new warning or overfull box occurred. The single underfull box also occurs in the fixed edition.

Final suggested patch SHA-256: `807d2737363f42d06886034ac9757eed6ea1c8ca1fb224b8559806d0f052f2eb`. Final trial PDF SHA-256: `3eb9668ce9bcd1745c2568d6f042edee882e09db22ceafced8e39fa8d992069a`.
