# Manuscript v111

Lemma 6.4 (p. 35) allows any binary $\Sigma_1$ formula $L(x,w)$ and any fixed finite family $(D_j(x))_{j<m}$ of unary $\Sigma_1$ formulas. Each sequence entry $x$ must admit some $j<m$ for which $L(x,\bar j)\land D_j(x)$ holds. The finite disjunction over $j$ is $\Sigma_1$, so the lemma’s first assertion gives a $\Sigma_1$ formula for the condition on all entries, with the equivalence provable in PA. The proof allows partial and many-valued relations. When $m=0$, the disjunction is false and the condition on all entries holds exactly at length zero. [Lemma and proof](../manuscript/latex/sections/05a-internal-syntax.tex#L291) · [Correspondence](../FORMALIZATION_STATUS_V111.md#numbered-statements)

In the syntax application (p. 36), $L$ is the graph of the primitive-recursive program that reads a node’s constructor number. The branch indexed by that number tests the label if the constructor requires one. Lean’s `coefficients` applies `finiteMembership` to the predicate `recordCarrier`. The term and formula predicates also require the parse to end with one tree of the requested sort. [Syntax application](../manuscript/latex/sections/05a-internal-syntax.tex#L360) · [Constructor records](../Lean/CategoricalEssentialIncompleteness/V46SyntacticSyntaxCoding.lean#L64) · [Parse condition](../Lean/CategoricalEssentialIncompleteness/V46SyntacticSyntaxAcceptance.lean#L26)

| v111 artifact | SHA-256 |
|---|---|
| [Manuscript PDF, 107 pages](../manuscript/logical_consequence_and_essential_incompleteness_v111.pdf) | `79d622001dbcb13c94cc66efc136bf64dd75f5e789432707bc52bbb2a1ddaf42` |
| [LaTeX source archive](../manuscript/logical_consequence_v111_source.zip) | `0d3dbe56d4554c22b1c34e68dbb42b2cec8e11e076159d1268268a104e9c8816` |

A clean build from the 27-file archive reproduced the 107-page PDF byte for byte. All 165 labels retain their numbering. Relative to the first v111, Theorem 5.3 moves from page 27 to 28, Lemma 6.3 from 32 to 33, and Proposition 6.6 from 37 to 38. All 45 cited bibliography entries resolve. [Manuscript receipt](V111_MANUSCRIPT_VERIFICATION.json) · [Copyedit and referee decisions](reviews/V111_COPYEDITS.md)

## WSL2 verification

Fetch the corrected v111 on `main`. The following commands select its commit, check both artifact hashes in a detached worktree, and run the manuscript and WSL2 verification at that SHA. Record the printed SHA in the reports.

```sh
set -e
git fetch origin
edition_sha=$(git log -1 --format=%H --diff-filter=AM origin/main -- manuscript/logical_consequence_and_essential_incompleteness_v111.pdf)
: "${edition_sha:?v111 PDF missing from origin/main}"
verification_dir="../CEI-verify-v111-$(git rev-parse --short=12 "$edition_sha")"
git worktree add --detach "$verification_dir" "$edition_sha"
cd "$verification_dir"
git rev-parse HEAD
sha256sum --check <<'SHA256'
79d622001dbcb13c94cc66efc136bf64dd75f5e789432707bc52bbb2a1ddaf42  manuscript/logical_consequence_and_essential_incompleteness_v111.pdf
0d3dbe56d4554c22b1c34e68dbb42b2cec8e11e076159d1268268a104e9c8816  manuscript/logical_consequence_v111_source.zip
SHA256
python3 scripts/verify.py --manuscript-only
bash scripts/verify-wsl.sh
```

The declarations `FiniteSigmaOne.selected_entries_PA` and `FiniteSigmaOne.selected_entries_model` prove the PA equivalence and its interpretation in every model of PA, respectively. The focused build completed 1,490 Lake jobs. Lean replayed the two proof modules and the statement checks, and verified that for `s = 0` membership is equivalent in every PA model to the sequence code being zero. The five audited declarations used only `propext`, `Classical.choice` and `Quot.sound`. [Proofs](../Lean/CategoricalEssentialIncompleteness/V46SelectorGraph.lean) · [Focused verification](V111_LEMMA_6_4_VERIFICATION.md)

For the corrected edition, ten focused kernel replays passed for the comparison theorems, Lemma 6.4, Theorem 5.3 and the fork. Lean also checked the empty-family case in every model of PA. The tested proof sources and verification configuration match the first v111 commit. [Modules and results](reviews/V111_COPYEDITS.md#verification)

The v109 focused run covered the comparison and represented-subobject modules and their checks. The last full WSL2 replay and official Comparator preflight tested v107 at `569f67d655e9c7024a0b6637ca707d43ac745bd4`. [v109 focused run](V109_FOCUSED_LEAN_VERIFICATION.md) · [v107 full replay](V107_WSL2_LEAN_VERIFICATION.md)

The full WSL2 replay above, the two independent whole-paper readings and the official full Comparator preflight are pending for corrected v111. Each report must identify the tested SHA. Commit the completed reports directly to `main`. Palomar submission remains on hold. [Project instructions](../AGENTS.md)
