# Review of the author's v111 abstract and Preface

The text reviewed is the author's revision at `cb69c33e843f75459abc276d45d95b719b25acc3`. The comparison text is `e3045ae`. The [citation-only revision at `fa3fd12`](https://github.com/flengyel/CategoricalEssentialIncompleteness/commit/fa3fd12f19c56cf26b800ac2f509bd81f114a2bd) added Montagna, p. 105. The author then accepted the recommendations. The findings below refer to the reviewed text.

## Changes adopted

- The abstract and Preface now say “representing computable functions in a given theory.”
- The abstract introduces the subobjects represented by the disjoint pair of restriction idempotents. The assigned sentences are provable on the first subobject and refutable on the second. A separate sentence gives the adjunction.
- The abstract states that each of the three recursion categories has a consistent, essentially incomplete theory internal to its restriction idempotent completion. The next sentence names the three examples. The Preface keeps Heller’s quotation and identifies one oracle program that works for every binary representation of a fixed Miller sequence.
- The Preface footnote explains that Heller’s 1990 definition requires prodominicality and cites Proposition 5.1 and §9. It cites Montagna, p. 106, for the failure of dominicality. The arithmetic example cites p. 105 for the syntactic category.

Counting headings, footnotes and acknowledgment with `detex -l` and `wc -w`, the abstract has 205 words and the Preface 242, down from a combined 468 to 447. The [190-word version](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/7ac59313403a46e500a643def0e59c8e13d25a36/manuscript/latex/abstract.tex) named the applications without making the common internal conclusion explicit in that sentence.

[Current galley](galley.json) · [Current abstract compared with the approved arXiv field](abstract-diff.md) · [Galley before these changes](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/fa3fd12f19c56cf26b800ac2f509bd81f114a2bd/docs/reviews/V111_FRONT_MATTER/galley.json)

## Abstract

The revised abstract states the historical problem, the reversal from a theory to a recursion category, the essential-incompleteness criterion, the universal property and the three applications. The mathematical claims agree with Theorem 4.7, Corollary 4.8, Lemma 8.9, Theorem 9.7 and Proposition 10.8. In particular, the claim of essential incompleteness concerns the generated theory when it is consistent. The Miller ordered-field theory has its own language, and the cosheaf application also gives a first-order theory. The shared conclusion for the three examples is accurate.

- **Representability.** In both passages, “its computable functions” can suggest functions whose totality the given theory proves. “Instead of representing computable functions in a given theory, we begin with a recursion category” expresses the intended reversal.
- **The sentence assignment.** In “sending the pair into theorems and refutations,” a refutation can mean a proof. The assignment takes values in sentences, and its value on the second subobject has a provable negation. Write “with an assignment of sentences that are provable on the first subobject and refutable on the second.” If the generation step needs a gloss, “The pair specifies which propositional atoms to assert and which to refute” suffices.
- **Oracle computation.** The uniform witness in §9 is a program. Its run can depend on the oracle. “The second example concerns what one oracle program can compute from every binary representation of a fixed Miller sequence” gives both quantifiers and identifies the sequence.

## Preface

Di Paola and Heller state their incompleteness program on pp. 594–596 of their 1987 paper, define recursion categories in Definition 4.2 on p. 601, and reserve their algebraization for subsequent work on p. 629. The new opening represents that history accurately. The quotation from Heller (1990) is on p. 1252.

Montagna defines the unprimed category on p. 105 of his 1989 paper. Its morphisms are program indices modulo equality provable in PA with a single proof for all inputs. On p. 106 he explains that this category fails dominicality. The preceding Preface gave the reason this example qualifies. One footnote after “we begin with a recursion category” would suffice: “We use Heller’s 1990 definition, which requires prodominicality in place of dominicality.” Cite Heller, Proposition 5.1 and §9, and Montagna, p. 106.

The combined passages are shorter. Counting the author's source with `detex -l` and `wc -w`, the abstract grew from 184 to 233 words and the Preface fell from 344 to 235, including headings and acknowledgment. Every sentence of the Preface's opening paragraph also occurs in the abstract, apart from citations and punctuation. A further cut would leave Heller's quotation in the Preface and name the three examples in one sentence in the abstract.

[Montagna (1989)](https://doi.org/10.1305/ndjfl/1093634998) · [Author's revision](https://github.com/flengyel/CategoricalEssentialIncompleteness/commit/cb69c33e843f75459abc276d45d95b719b25acc3)
