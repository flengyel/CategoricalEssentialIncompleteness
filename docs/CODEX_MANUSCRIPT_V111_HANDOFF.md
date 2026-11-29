# Manuscript v111

Lemma 6.4 (p. 36) allows any binary $\Sigma_1$ formula $L(x,w)$ and any fixed finite family $(D_j(x))_{j<m}$ of unary $\Sigma_1$ formulas. Each sequence entry $x$ must admit some $j<m$ for which $L(x,\bar j)\land D_j(x)$ holds. The finite disjunction over $j$ is $\Sigma_1$, so the lemma’s first assertion gives a $\Sigma_1$ formula for the condition on all entries, with the equivalence provable in PA. The proof allows partial and many-valued relations. When $m=0$, the disjunction is false and the condition on all entries holds exactly at length zero. [Lemma and proof](../manuscript/latex/sections/05a-internal-syntax.tex#L291) · [Correspondence](../FORMALIZATION_STATUS_V111.md#numbered-statements)

In the syntax application (p. 37), $L$ is the graph of the primitive-recursive program that reads a node’s constructor number. The branch indexed by that number tests the label if the constructor requires one. Lean’s `coefficients` applies `finiteMembership` to the predicate `recordCarrier`. The term and formula predicates also require the parse to end with one tree of the requested sort. [Syntax application](../manuscript/latex/sections/05a-internal-syntax.tex#L361) · [Constructor records](../Lean/CategoricalEssentialIncompleteness/V46SyntacticSyntaxCoding.lean#L64) · [Parse condition](../Lean/CategoricalEssentialIncompleteness/V46SyntacticSyntaxAcceptance.lean#L26)

| v111 artifact | SHA-256 |
|---|---|
| [Manuscript PDF, 108 pages](../manuscript/logical_consequence_and_essential_incompleteness_v111.pdf) | `9df6dea2730c40977c292ad66742dadf60524809ad8935149bea87c68e3fa6eb` |
| [LaTeX source archive](../manuscript/logical_consequence_v111_source.zip) | `b68b120525b9b97f32f70d75cef558172112ab53041da103ce2087d6f90cdd76` |

A clean build from the 27-file archive reproduced the 108-page PDF byte for byte. All 165 labels retain their numbering from manuscript commit `0c9ae290`. 16 label destinations moved to another page. All 45 cited bibliography entries resolve. The preceding edition at `0c9ae290` moved 20 label destinations relative to `3e987270`. [Manuscript receipt](V111_MANUSCRIPT_VERIFICATION.json) · [Repeat review](reviews/V111_REPEAT/synthesis.md) · [Previous recheck](reviews/V111_RECHECK/synthesis.md) · [Earlier v111 decisions](reviews/V111_SECOND_COPYEDIT/synthesis.md)

## WSL2 verification

Fetch the corrected v111 on `main`. The following commands select its commit, check both artifact hashes in a detached worktree, and run verification at that SHA. The setup script installs the pinned toolchain, fetches the dependencies and Mathlib cache into the new worktree, and invokes the full WSL2 verifier once. Record the printed SHA in the reports.

```sh
set -e
git fetch origin
edition_sha=$(git log -1 --format=%H --diff-filter=AM origin/main -- manuscript/logical_consequence_and_essential_incompleteness_v111.pdf)
: "${edition_sha:?v111 PDF missing from origin/main}"
verification_dir=$(mktemp -d "../CEI-verify-v111-$(git rev-parse --short=12 "$edition_sha")-XXXXXX")
git worktree add --detach "$verification_dir" "$edition_sha"
cd "$verification_dir"
git rev-parse HEAD
sha256sum --check <<'SHA256'
9df6dea2730c40977c292ad66742dadf60524809ad8935149bea87c68e3fa6eb  manuscript/logical_consequence_and_essential_incompleteness_v111.pdf
b68b120525b9b97f32f70d75cef558172112ab53041da103ce2087d6f90cdd76  manuscript/logical_consequence_v111_source.zip
SHA256
python3 scripts/verify.py --manuscript-only
bash scripts/setup-wsl.sh
```

The declarations `FiniteSigmaOne.selected_entries_PA` and `FiniteSigmaOne.selected_entries_model` prove the PA equivalence and its interpretation in every model of PA, respectively. The focused build completed 1,490 Lake jobs. Lean replayed the two proof modules and the statement checks, and verified that for `s = 0` membership is equivalent in every PA model to the sequence code being zero. The five audited declarations used only `propext`, `Classical.choice` and `Quot.sound`. [Proofs](../Lean/CategoricalEssentialIncompleteness/V46SelectorGraph.lean) · [Focused verification](V111_LEMMA_6_4_VERIFICATION.md)

At `3e987270` the focused build completed 1,235 Lake jobs. Kernel replays passed for the diagonal comparison, free adjunction and interpretation of the theorem subobject in Proposition 4.1. [Three focused checks](reviews/V111_SECOND_COPYEDIT/synthesis.md)

At v111 commit `f0eb63df`, ten focused kernel replays passed for the comparison theorems, Lemma 6.4, Theorem 5.3 and the fork. Lean also checked the empty-family case in every model of PA. The tested proof sources and verification configuration match the first v111 commit. [Modules and results](reviews/V111_COPYEDITS.md#verification)

The v109 focused run covered the comparison and represented-subobject modules and their checks. The last full WSL2 replay and official Comparator preflight tested v107 at `569f67d655e9c7024a0b6637ca707d43ac745bd4`. [v109 focused run](V109_FOCUSED_LEAN_VERIFICATION.md) · [v107 full replay](V107_WSL2_LEAN_VERIFICATION.md)

The focused Lean 4.35.0-rc2 build for manuscript commit `0c9ae290bbb9074a8ca31230e384ba67d1688809` completed 2,265 Lake jobs. Kernel replay passed for all five modules covering the range-functor inclusion in Proposition B.8, the finite prefix and unanimity arguments in Lemma 9.1 for the chosen representation, and the program-index lift and diagonal pair in Corollary D.2. The ten declarations inspected depend only on `propext`, `Classical.choice` and `Quot.sound`. All 2,705 project Lean sources and the build inputs match the reviewed tree at `3e987270`. All 16 dependency revisions match the pinned manifest. The extension to an arbitrary recursive pairing is the external recoding argument in the correspondence. [Focused kernel receipt](reviews/V111_RECHECK/kernel-receipt.txt)

The repeat review replayed nine project modules with the pinned Lean kernel. These include the logical comparison, the free first-order adjunction, evaluation of closed theories, the enumeration of a c.e. carrier, the transported derivation algebra, and the indexed arithmetic rules. The eighteen inspected declarations used only the permitted axioms. [Results and scope](reviews/V111_REPEAT/independent.md)

For the strictness paragraph after Proposition 10.8, complete the kernel proof that the closed sentence $\forall x\,\forall y\,(x=y)$ does not belong to either endpoint theory. Link the two-element model's ordinary soundness argument to the endpoint derivations. The checked attachment already constructs the sentence and its erasure, proves membership in the pullback along erasure, and derives strictness from nonmembership. [Exact target and checked proof](reviews/V111_REPEAT/endpoint.md)

The full WSL2 replay above, the two independent whole-paper readings and the official full Comparator preflight are pending for corrected v111. Each report must identify the tested SHA. Commit the completed reports directly to `main`. Palomar submission remains on hold. [Project instructions](../AGENTS.md)
