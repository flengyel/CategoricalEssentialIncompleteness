# Manuscript v111

Lemma 6.4 (p. 35) allows any binary $\Sigma_1$ formula $L(x,w)$ and any fixed finite family $(D_j(x))_{j<m}$ of unary $\Sigma_1$ formulas. Each sequence entry $x$ must admit some $j<m$ for which $L(x,\bar j)\land D_j(x)$ holds. The finite disjunction over $j$ is $\Sigma_1$, so the lemma’s first assertion gives a $\Sigma_1$ formula for the condition on all entries, with the equivalence provable in PA. The proof allows partial and many-valued relations. When $m=0$, the disjunction is false and the condition on all entries holds exactly at length zero. [Lemma and proof](../manuscript/latex/sections/05a-internal-syntax.tex#L291) · [Correspondence](../FORMALIZATION_STATUS_V111.md#numbered-statements)

In the syntax application (p. 36), $L$ is the graph of the primitive-recursive program that reads a node’s constructor number. The branch indexed by that number tests the label if the constructor requires one. Lean’s `coefficients` applies `finiteMembership` to the predicate `recordCarrier`. The term and formula predicates also require the parse to end with one tree of the requested sort. [Syntax application](../manuscript/latex/sections/05a-internal-syntax.tex#L355) · [Constructor records](../Lean/CategoricalEssentialIncompleteness/V46SyntacticSyntaxCoding.lean#L64) · [Parse condition](../Lean/CategoricalEssentialIncompleteness/V46SyntacticSyntaxAcceptance.lean#L26)

| v111 artifact | SHA-256 |
|---|---|
| [Manuscript PDF, 107 pages](../manuscript/logical_consequence_and_essential_incompleteness_v111.pdf) | `7b2912d851092d93b7afe274a139555163b31f47f9af1cf66cc1a70533a77398` |
| [LaTeX source archive](../manuscript/logical_consequence_v111_source.zip) | `20cb52359608ba3c788cd93b0121db12b0ae8045d185c0e833538782267d894f` |

A clean build from the 27-file archive reproduced the PDF byte for byte. All 165 named labels retain their v110 numbering and pages. Only pages 1, 35 and 36 changed. [Manuscript receipt](V111_MANUSCRIPT_VERIFICATION.json)

## WSL2 verification

Fetch the commit that added the v111 PDF to `main`. Record its full SHA and run the checks in a clean detached worktree at that SHA.

```sh
set -e
git fetch origin
edition_sha=$(git log -1 --format=%H --diff-filter=A origin/main -- manuscript/logical_consequence_and_essential_incompleteness_v111.pdf)
git worktree add --detach ../CEI-verify-v111 "${edition_sha:?v111 PDF missing from origin/main}"
cd ../CEI-verify-v111
git rev-parse HEAD
python3 scripts/verify.py --manuscript-only
```

The declarations `FiniteSigmaOne.selected_entries_PA` and `FiniteSigmaOne.selected_entries_model` prove the PA equivalence and its interpretation in every model of PA, respectively. The focused build completed 1,490 Lake jobs. Lean replayed the two proof modules and the statement checks, and verified that for `s = 0` membership is equivalent in every PA model to the sequence code being zero. The five audited declarations used only `propext`, `Classical.choice` and `Quot.sound`. [Proofs](../Lean/CategoricalEssentialIncompleteness/V46SelectorGraph.lean) · [Focused verification](V111_LEMMA_6_4_VERIFICATION.md)

The v109 focused run covered the comparison and represented-subobject modules and their checks. The last full WSL2 replay and official Comparator preflight tested v107 at `569f67d655e9c7024a0b6637ca707d43ac745bd4`. [v109 focused run](V109_FOCUSED_LEAN_VERIFICATION.md) · [v107 full replay](V107_WSL2_LEAN_VERIFICATION.md)

For v111, run `bash scripts/verify-wsl.sh`, complete the two independent whole-paper readings required by the project instructions, and run the official full Comparator preflight. These checks are pending. Each report must identify the tested SHA. Commit the completed reports directly to `main`. Palomar submission remains on hold. [Project instructions](../AGENTS.md)
