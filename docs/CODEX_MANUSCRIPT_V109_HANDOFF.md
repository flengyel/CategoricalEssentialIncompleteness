# Manuscript v109

Theorem 3.1 gives a range witness for noncoverage. For every total $g$ supplied by the comparison with $(Fg)^*P=(Fg)^*N=0$, the range of $Fg$ is disjoint from $P\vee N$. If $F(1_U)\ne0$, that range is nonzero and the join is proper. The range calculation removes the hypothesis on preservation of joins by inverse image from Theorem 3.1, Corollaries 3.2 and 3.3 and Theorem 4.2. In Theorem 4.2 it applies to $\widehat F(\theta g)$. The splitting extension carries a putative source cover to a target cover. Corollary 4.3 still assumes stable inverse-image joins to pull back a complementary separator. [Theorem 3.1 and its corollaries](../manuscript/latex/sections/03-sections-and-inseparability.tex) · [Theorem 4.2 and Corollary 4.3](../manuscript/latex/sections/03a-internal-theories.tex)

The abstract identifies the completion of the recursion category over the theorem object. Table 1 cites the proofs of initiality for parameter-dependent axioms. Section 1.5.3 compares the internal and classical separator criteria for the same numerical pair. It records the Turing degree of Jeřábek’s translation and identifies the restriction on which the first-order fork theory is conservative. Section E.7 names the two equations for the Miller derivation fold. The [v108 referee report](reviews/V108_REFEREE_AND_WRITING/synthesis.md) examined [496aa305](https://github.com/flengyel/CategoricalEssentialIncompleteness/tree/496aa305df87bb9a126f9769f6c9e7613fa5d1f7).

## WSL2 verification

The [v109 manuscript check](V109_MANUSCRIPT_VERIFICATION.json) passed. The [focused Lean build](V109_FOCUSED_LEAN_VERIFICATION.md) completed 1,242 Lake jobs including the revised comparison modules, their statement checks and the §2.1 correspondence.

Fetch `origin/cei-manuscript-v109`, record its full commit SHA and run the checks in a clean detached worktree at that SHA. Verify the manuscript with `python3 scripts/verify.py --manuscript-only`. Use the [WSL2 procedure](CODEX_WSL2_PALOMAR_SUBMISSION.md) for the full replay, both independent whole-paper readings and the official full Comparator preflight. The last complete [WSL2 replay and official Comparator preflight](V107_WSL2_LEAN_VERIFICATION.md) cover v107 at `569f67d655e9c7024a0b6637ca707d43ac745bd4`. The v109 full replay, both readings and official preflight are pending. The previous private-intake instruction selected the v107 SHA. No v109 submission or registration is recorded here.

Read the [four revised correspondence entries](../FORMALIZATION_STATUS_V109.md#numbered-statements) against the [comparison source](../Lean/CategoricalEssentialIncompleteness/V46Comparison.lean) and the [logical comparison source](../Lean/CategoricalEssentialIncompleteness/V46LogicalComparison.lean). `comparison_zero_inverse_images` supplies a total witness without a nonzero identity hypothesis. `range_inf_sup_of_empty_preimages` applies to every morphism with both inverse images zero. `range_witness_of_empty_preimages` uses totality and nontriviality at the source, and `comparison_range_witness` packages the conclusions for the diagonal witness. In Theorem 4.2, `logical_comparison_target` applies `noncoverage_of_empty_preimages` on the interpreted sentence object. Also check the represented-subobject correspondence and its local surjectivity criterion at the object fixed in §2.1.

| v109 artifact or passage | Value |
|---|---|
| [Manuscript PDF](../manuscript/logical_consequence_and_essential_incompleteness_v109.pdf) | 107 pages, SHA-256 `f97fbb420da319bafd9186d3f0137e85e93029501037a3bd7a8f72e12215704d` |
| [Source archive](../manuscript/logical_consequence_v109_source.zip) | SHA-256 `72abb703f2cff10204d955db2c9418df24e66c91128a59eb19cdc24087a939a6` |
| Theorem 3.1 and Corollaries 3.2 and 3.3 | pp. 13–14 |
| Theorem 4.2 and Corollary 4.3 | pp. 17–18 |
| Theorem 4.7 | pp. 22–24, initiality clause p. 23 |
| Corollary 4.8 | p. 24, including the Boolean assignment |
| Lemma 8.9 | p. 64 |

The [metadata](../Lean/formalization.yaml) cites the PDF on the v109 edition branch. The SHA-256 of its parsed description, including the selection paragraph, is `b78928448f32259245e350c0e85ea7e5900b2f9fed1a89ed4d7c1628b71599c8`. Compare it with [the Palomar text](PALOMAR_ABSTRACT.txt) without its final newline. Compare the renderer’s “Notes from the statement file” with the opening module comment of [Challenge.lean](../Lean/CEIPalomar/Challenge.lean), expected SHA-256 `e12cd7d9831f1e91a6ead9803514ccda083a4ed936c4db3be42090818b86339e`.
