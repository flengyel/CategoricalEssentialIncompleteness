# Manuscript v111

Lemma 6.4 (p. 36) allows any binary $\Sigma_1$ formula $L(x,w)$ and any fixed finite family $(D_j(x))_{j<m}$ of unary $\Sigma_1$ formulas. Each sequence entry $x$ must admit some $j<m$ for which $L(x,\bar j)\land D_j(x)$ holds. The finite disjunction over $j$ is $\Sigma_1$, so the lemma’s first assertion gives a $\Sigma_1$ formula for the condition on all entries, with the equivalence provable in PA. The proof allows partial and many-valued relations. When $m=0$, the disjunction is false and the condition on all entries holds exactly at length zero. [Lemma and proof](../manuscript/latex/sections/05a-internal-syntax.tex#L291) · [Correspondence](../FORMALIZATION_STATUS_V111.md#numbered-statements)

In the syntax application (p. 37), $L$ is the graph of the primitive-recursive program that reads a node’s constructor number. The branch indexed by that number tests the label if the constructor requires one. Lean’s `coefficients` applies `finiteMembership` to the predicate `recordCarrier`. The term and formula predicates also require the parse to end with one tree of the requested sort. [Syntax application](../manuscript/latex/sections/05a-internal-syntax.tex#L361) · [Constructor records](../Lean/CategoricalEssentialIncompleteness/V46SyntacticSyntaxCoding.lean#L64) · [Parse condition](../Lean/CategoricalEssentialIncompleteness/V46SyntacticSyntaxAcceptance.lean#L26)

| v111 artifact | SHA-256 |
|---|---|
| [Manuscript PDF, 108 pages](../manuscript/logical_consequence_and_essential_incompleteness_v111.pdf) | `e23fa5c206e925155a80bcb24f6683ca7c7dd5d60ab3c53776395872becd3486` |
| [LaTeX source archive](../manuscript/logical_consequence_v111_source.zip) | `a423dc383ed2a0e617b055227bb4aa79c983b32483d7e942e4f2c3a2149ceff3` |

A clean build from the 27-file archive reproduced the 108-page PDF byte for byte. Compared with manuscript commit `53366efb`, only p. 4 changed. The preface now identifies the three registered theorems. All 165 labels retain their numbers and page destinations, and all 45 cited bibliography entries resolve. [Manuscript receipt](V111_MANUSCRIPT_VERIFICATION.json) · [Review decisions](reviews/V111_CONSECUTIVE/README.md)

## WSL2 verification

Fetch `origin/main` and run the verifier from a checkout containing the production proofs. The script freezes the latest commit that changed the mathematical sources, correspondence or verification inputs, records the full SHA, and creates a detached worktree. It checks the PDF and ZIP against the manifest before invoking the pinned WSL2 setup. A later report can use an explicit 40-character SHA as its argument. Preserve the worktree and the wrapper receipt.

```sh
git fetch origin
git show origin/main:scripts/verify-edition-wsl.sh | bash -s --
```

The declarations `FiniteSigmaOne.selected_entries_PA` and `FiniteSigmaOne.selected_entries_model` prove the PA equivalence and its interpretation in every model of PA, respectively. The focused build completed 1,490 Lake jobs. Lean replayed the two proof modules and the statement checks, and verified that for `s = 0` membership is equivalent in every PA model to the sequence code being zero. The five audited declarations used only `propext`, `Classical.choice` and `Quot.sound`. [Proofs](../Lean/CategoricalEssentialIncompleteness/V46SelectorGraph.lean) · [Focused verification](V111_LEMMA_6_4_VERIFICATION.md)

At `3e987270` the focused build completed 1,235 Lake jobs. Kernel replays passed for the diagonal comparison, free adjunction and interpretation of the theorem subobject in Proposition 4.1. [Three focused checks](reviews/V111_SECOND_COPYEDIT/synthesis.md)

At v111 commit `f0eb63df`, ten focused kernel replays passed for the comparison theorems, Lemma 6.4, Theorem 5.3 and the fork. Lean also checked the empty-family case in every model of PA. The tested proof sources and verification configuration match the first v111 commit. [Modules and results](reviews/V111_COPYEDITS.md#verification)

The v109 focused run covered the comparison and represented-subobject modules and their checks. The last full WSL2 replay and official Comparator preflight tested v107 at `569f67d655e9c7024a0b6637ca707d43ac745bd4`. [v109 focused run](V109_FOCUSED_LEAN_VERIFICATION.md) · [v107 full replay](V107_WSL2_LEAN_VERIFICATION.md)

The focused Lean 4.35.0-rc2 build for manuscript commit `0c9ae290bbb9074a8ca31230e384ba67d1688809` completed 2,265 Lake jobs. Kernel replay passed for all five modules covering the range-functor inclusion in Proposition B.8, the finite prefix and unanimity arguments in Lemma 9.1 for the chosen representation, and the program-index lift and diagonal pair in Corollary D.2. The ten declarations inspected depend only on `propext`, `Classical.choice` and `Quot.sound`. All 2,705 project Lean sources and the build inputs match the reviewed tree at `3e987270`. All 16 dependency revisions match the pinned manifest. The original focused run used the canonical coding. The production modules below also check arbitrary computable coding choices. [Focused kernel receipt](reviews/V111_RECHECK/kernel-receipt.txt)

The repeat review replayed nine project modules with the pinned Lean kernel. These include the logical comparison, the free first-order adjunction, evaluation of closed theories, the enumeration of a c.e. carrier, the transported derivation algebra, and the indexed arithmetic rules. The eighteen inspected declarations used only the permitted axioms. [Results and scope](reviews/V111_REPEAT/independent.md)

After Proposition 10.8, the production proof derives ordinary two-element soundness for the signed endpoint derivations, refutes universal equality at each endpoint, and proves both strict inclusions and the global strict subobject inequality. For Lemma 9.1 the production proofs allow arbitrary computable pairings and an effective oracle-program enumeration. For the preceding existence assertion, the fixed point uses the original program coordinate under the chosen enumeration and rational coding. The §9 production modules carry these choices through the cut reduction, the singleton-name separator, Theorem 9.7 and Corollary 9.8. The §4.1 order comparison uses the ordinary subobject pullback along negation. [Existence](../Lean/CategoricalEssentialIncompleteness/V46MillerCodingExistence.lean) · [Incompleteness and associated categories](../Lean/CategoricalEssentialIncompleteness/V46MillerCodingConsequencesChecks.lean) · [Ordinary subobject comparison](../Lean/CategoricalEssentialIncompleteness/V46RepresentedSubobjectOperationsChecks.lean). [Endpoint proofs](../Lean/CategoricalEssentialIncompleteness/V46ForkEndpointStrictness.lean) · [Unanimity](../Lean/CategoricalEssentialIncompleteness/V46MillerCodingUnanimity.lean) · [Cylinder images](../Lean/CategoricalEssentialIncompleteness/V46MillerCodingCylinders.lean)

The full WSL2 replay, two independent assertion-by-assertion formal audits of the revision tested on WSL2, and the official full Comparator preflight are pending for corrected v111. The [editorial reading ledger](reviews/V111_CONSECUTIVE/README.md) records the editorial readings by revision. Each report must identify the tested SHA. Commit the completed reports directly to `main`. Palomar submission remains on hold. [Project instructions](../AGENTS.md)
