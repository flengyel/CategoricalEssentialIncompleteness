# Referee findings and dispositions

The three appointed readers voted **yes** on the question in the [assignment](assignment.md). Two votes were required. Each accepted the introduction as printed. Their editorial priorities differed.

| Seat and remit | Independent filing | Exchange and final recommendation |
|---|---|---|
| M, mathematical referee | [Criterion, universal property, hypotheses and applications](m-initial.md) | [Optional indication of which applications use the comparison theorem](m-replies.md) |
| W, mathematical writing referee | [First reading, notation, definition order and directions to proofs](w-initial.md) | [Split the lifting hypothesis in §1.2](w-replies.md) |
| R, mathematical writing referee reading as a logician | [Motivation, examples, antecedents and comparisons](r-initial.md) | [State the ordered-field sentence realizing the strict cuts](r-replies.md) |

Each reader independently read §1 before viewing the preface, abstract, contents and cited body passages. The three readers independently recovered the consistency and completeness assumptions of the opening example, the difference between a logical translation and a theory morphism, and the order of quantifiers in the Miller example. M and W checked the free theory and the one-element interpretation against §§4.5–4.6. W and R examined the four related-work subsections and Table 1. M and R distinguished the arithmetic, Miller and cosheaf arguments against the corresponding results. All three consulted the Stanford edition of *Mathematical Writing*. This was an author-side review by AI readers.

## Recommendations

The field sentence in §1.4 has the strongest claim on a reader’s attention. It makes a specific inference available on first reading and costs one sentence. Both other readers checked it against Theorem 9.7. Splitting the conditional in §1.2 would address a different difficulty, distinguishing the partial morphism in the target from the morphism in the source whose image it is. Keep its hypotheses, including the order of the summand inverse images. The [summary](README.md) gives both recommendations.

M also suggested an optional indication of which constructions use Theorem 4.2 or Corollary 4.3. Use the narrower wording recorded below if a sentence is added. R’s optional transition between Jeřábek’s conservative translation and the three-point construction would identify the extra requirement in Proposition 10.8, a retraction of a specified inclusion commuting with both transition maps. The comparisons themselves should stay. No reader called for structural shortening or an additional section-by-section synopsis.

## Reciprocal findings

| Challenge | Proponent’s disposition and challenger’s closing reply |
|---|---|
| R challenged M’s wording about “the cosheaf arguments.” | M narrowed the reference to Corollary 4.3 to the **propositional** cosheaf realization. Proposition 10.8 uses Corollary 4.8 for the internal first-order theory and restriction to the propositional language for the endpoint claim. R accepted. |
| M challenged R’s suggestion to direct readers to §4.6 for a comparison with Voutsadakis. | R withdrew that suggestion. Section 4.6 cites the adjunction and identifies the substitution involved. M accepted. |
| W challenged M’s description of Appendix A.1 as proceeding “through finite rule trees.” | M corrected the description. Appendix A.1 constructs paths in the graph of lists from the empty list to a singleton. The reference to Appendix A.1 was correct. W accepted. |

Every initial filing, disposition and closing reply was received within its assigned interval. No deductions, abstentions or unresolved challenges. These three corrections concern the review record and proposed wording. They identify no error in the printed introduction.

## Source and checks

The review used the manuscript and PDF at commit `620f314a7131f47d2de532f42d83b7c46f9eae31`. The [manifest](SHA256SUMS) records the Git file paths and hashes, including the PDF. Its SHA-256 is `6ed8a17aedcc9da8879c50115e7696521e48ae85b4a16379f87a1b8a219fab33`. The [draw record](draw.json) includes the hashes of all three initial reports before exchange.

Control 4 was selected uniformly from the four predeclared questions after all initial filings. A fourth reader located the three signatures and Appendix A.1 from the printed text and the source before seeing the panel’s answers. All three initial filings give the correct destinations. W’s correction above concerns M’s added description of the proof. A separate reader also followed the links to the principal results and inspected the printed table. [Blind check](spot.md) · [PDF navigation](pdf-navigation.md)
