# Editorial readings of the revised v111

The two final readers accepted the [same manuscript](https://github.com/flengyel/CategoricalEssentialIncompleteness/commit/b9315859302e68c2d90ca8f22aff52d6cca783ac). The source revision is `b9315859302e68c2d90ca8f22aff52d6cca783ac`. Its PDF has 112 pages and SHA-256 `40684d2ee699aa750cc3a30551e3e824a018ce56fef68d511185687a28af7872`. Its source archive has SHA-256 `fe5491f9729689b1537d8edec1a9797c4a3f73639b4c4326f2bde056f09ac3c0`.

| Filing | Reader | Coverage |
|---|---|---|
| [First sealed reading](reader-one.md) | `/root/deep_edition_reader_one`, OpenAI `gpt-6.1-sol` | The full editorial reading, the source-archive comparison and the reinspection of every changed page are delimited in the report. |
| [Second sealed reading](reader-two.md) | `/root/final_program_two`, OpenAI `gpt-6.2-astra` | Independent reading of the final galley, filed before comparing the first report. |

The first final filing was sealed at 06:59:26 UTC. The second reader then received the final artifacts and filed at 07:00 UTC on 29 November 2026. Both are OpenAI models. These readings cover the manuscript as mathematical prose. The two full WSL2 assertion audits remain at 0/2. [Focused kernel receipt](../initial-algebra-and-separability-kernel.json) · [Correspondence and outstanding obligations](../../../../FORMALIZATION_STATUS_V111.md)

## Changes between readings

The [initial reader](initial-word-break.md) found that “Equation” broke after its first letter on p. 34. The revised proof says that $J_T$ preserves composition by equation (3). Only that page changed in the first rebuild. A [later targeted reader](shoenfield-indexing.md) found that the zero index would give an empty equivalence class in the exposition of Shoenfield. The final text indexes class sizes by $n+1$. This targeted filing does not contribute to the final count.

The author restored the subject of the abstract and then asked for a shorter treatment of the whole problem. The [intervening first reading](author-abstract-first.md) identifies the fixes to the Shoenfield indexing and the separation examples. The final 184-word abstract opens with the element-free algebraic formulation of recursion theory and the program of algebraizing generalized incompleteness. It describes the reverse order of construction, the left adjoint, the criterion for a consistent generated theory and the three application settings. In the [first reading](high-level-first.md) and [second reading](high-level-second.md) of the shorter abstract, the second referee requested explicit credit for the diagonal method, a qualification on the Preface purpose sentence, and explicit source objects in Corollary 4.3. The final manuscript addresses all three. The qualification is attached directly to the author’s verbatim sentence. The two final readings compare the successive artifacts and identify the source they accept. [Approved-text comparison](../abstract-diff.md)

The [mathematical check of the abstract](initial/abstract-mathematics.md) and [independent language review](initial/abstract-language.md) discuss the scope of the biconditional and of the Miller example.

## Review of the mathematical additions

Before the final editorial readings, two mathematical readers and one writing reader answered [four questions](initial/questions.md) about the nullary rule, initial chain, change of parameter and Preface antecedent. They all identified that the draft needed to locate the theories more precisely. The first revision named the completion immediately before the purpose sentence. On the second full reading a reader found that the literal wording could still suggest the uncompleted category. The final revision defines the intended sense in a footnote on the sentence itself. [First mathematical reading](initial/mathematical-1.md) · [Second mathematical reading](initial/math-2.md) · [Writing reading](initial/writing-1.md) · [Reconciliation](initial/reconciliation.md)

The [snapshot patch](initial/snapshot.patch.gz) applies to `d24bbc1b`. The resulting files match the [frozen source hashes](initial/snapshot-sha256.txt).

The readers were `/root/sequential_initial` (OpenAI `gpt-6.2-astra`), `/root/sequential_constructors` (OpenAI Codex, model identifier unavailable in its filing) and `/root/all_suggestions` (OpenAI `gpt-6.1-sol`). After they filed, a [uniform random draw](initial/draw.json) selected question 4. An additional reader reconstructed the reference of “such theories” and its location from the source. [Independent spot-check](initial/spot.md)
