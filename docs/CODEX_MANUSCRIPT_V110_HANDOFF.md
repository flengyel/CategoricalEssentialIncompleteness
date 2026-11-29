# Manuscript v110

Section 1.5.3 (p. 9) corrects the attribution of Smullyan’s effectiveness hypothesis. If $E_i$ is the expression with Gödel number $i$, Chapter III, §8 assumes a single total recursive function $s$ with $s(i,n)=\ulcorner E_i(n)\urcorner$. The computable diagonal $i\mapsto s(i,i)$ gives the contradiction in Theorem 22 when every recursive set is definable. Theorem 23(b) assumes a consistent system and one predicate $H$ strongly separating a recursively inseparable pair. For that implication, a recursive separator of the sentence codes would pull back along the single computable map $n\mapsto\ulcorner H(n)\urcorner$ to a recursive separator of the given pair. Consistency makes the provable and refutable codes disjoint. Corollary 4.3 takes the corresponding inverse image along the total morphism $\theta:U\to S$ in the restriction category. [Manuscript passage](../manuscript/latex/sections/01-introduction.tex#L359-L387) · [Correspondence](../FORMALIZATION_STATUS_V110.md#sections-1-and-8) · [Smullyan, Chapter III, §§8 and 16–17](https://www.jstor.org/stable/j.ctt1b7x7ww.6)

| v110 artifact | SHA-256 |
|---|---|
| [Manuscript PDF, 107 pages](../manuscript/logical_consequence_and_essential_incompleteness_v110.pdf) | `644b028179aa3bfda3e094931f016297293d496e55403f8e79a7fe34d7cb794a` |
| [LaTeX source archive](../manuscript/logical_consequence_v110_source.zip) | `8f869d770a66c310c5c76683a60d5f24bd344ea5ec16a27b7f04f912945a9553` |

## WSL2 verification

Fetch the commit that added the v110 PDF to `main`. Record its full SHA and run the checks in a clean detached worktree at that SHA.

```sh
set -e
git fetch origin
edition_sha=$(git log -1 --format=%H --diff-filter=A origin/main -- manuscript/logical_consequence_and_essential_incompleteness_v110.pdf)
git worktree add --detach ../CEI-verify-v110 "${edition_sha:?v110 PDF missing from origin/main}"
cd ../CEI-verify-v110
git rev-parse HEAD
python3 scripts/verify.py --manuscript-only
```

The v110 manuscript check passed, and an independent build from the source archive reproduced the 107-page PDF byte for byte. All 165 named labels retain their v109 numbering and pages. [Manuscript receipt](V110_MANUSCRIPT_VERIFICATION.json)

Lean checked Corollary 4.3 for arbitrary objects $U,S$, total morphisms $\theta:U\to S$ and $\nu:S\to S$, and the bounds $a\le\theta^*t_0$ and $b\le\theta^*\nu^*t_0$ under the printed restriction-category hypotheses. The axiom report for `CategoricalEssentialIncompleteness.LocalConnectedness.domain_incompleteness` listed only `propext`. [Statement and proof](../Lean/CategoricalEssentialIncompleteness/RestrictionIdempotents.lean#L222)

The [v109 focused Lean run](V109_FOCUSED_LEAN_VERIFICATION.md) completed 1,242 Lake jobs and six kernel replays on the comparison and represented-subobject sources used in v110. The last [full WSL2 replay and official Comparator preflight](V107_WSL2_LEAN_VERIFICATION.md) tested v107 at `569f67d655e9c7024a0b6637ca707d43ac745bd4`.

For v110, run the full replay with `bash scripts/verify-wsl.sh`, complete the two independent whole-paper readings required by [the project instructions](../AGENTS.md), and run the official full Comparator preflight. These checks are pending. Each report must identify the tested SHA. The assignment ends with recording the verification results.
