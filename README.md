# Logical consequence and essential incompleteness in recursion categories

**Florian Lengyel** · Manuscript v204 · 4 December 2026

[Read the paper (PDF)](manuscript/logical_consequence_and_essential_incompleteness_v204.pdf) · [Read the LaTeX source](manuscript/latex/main.tex)

The Palomar publication in this repository includes the v204 PDF and its 26 TeX sources. [Publication tree](https://github.com/flengyel/CategoricalEssentialIncompleteness/tree/cei-manuscript-v204-palomar) · [Manuscript permission](manuscript/NOTICE.md)

[Manuscript handoff](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/b30c4a1da5355827ef9d334f8883175ab592a547/docs/CODEX_MANUSCRIPT_V204_HANDOFF.md) · [Current WSL2 instructions](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/b30c4a1da5355827ef9d334f8883175ab592a547/docs/CODEX_WSL2_CURRENT.txt)

## Reading the Lean proofs

Appendix E follows seven arguments into their Lean proofs. The correspondence table indexes all 79 numbered results and three numbered definitions. [Appendix E](manuscript/latex/appendices/e-reading-lean-proofs.tex) · [Correspondence](FORMALIZATION_STATUS_V204.md) · [Review of the revised passages](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/b30c4a1da5355827ef9d334f8883175ab592a547/docs/CODEX_MANUSCRIPT_V204_HANDOFF.md)

[Development repository](https://github.com/flengyel/CategoricalEssentialIncompleteness) · [Development of the manuscript](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/b30c4a1da5355827ef9d334f8883175ab592a547/docs/DEVELOPMENT_RECORD.md)

## Abstract

In their 1987 paper *Dominical categories: recursion theory without elements*, Robert A. Di Paola and Alex Heller introduced recursion categories as the setting for an algebraization of generalized incompleteness. They reserved the algebraization for subsequent work. This monograph aims to realize their objective. Instead of representing computable functions in a given theory, we begin with a recursion category and construct, under additional hypotheses, first-order theories internal to its restriction idempotent completion. Suppose the subobjects represented by a disjoint pair of restriction idempotents generate a consistent theory. That theory is essentially incomplete, meaning that it has no complete consistent internal extension in its language, exactly when the pair is inseparable. It is also initial among consistent theories with an assignment of sentences that are provable on the first subobject and refutable on the second. These initial theories assemble into a left adjoint to the functor taking a theory to its theorem and refutation subobjects. For each of three recursion categories, we construct a consistent, essentially incomplete theory internal to its restriction idempotent completion. The examples use Montagna's syntactic category for Peano arithmetic (assuming that Peano arithmetic is consistent), uniform oracle computation from all binary representations of a fixed Miller sequence, and cosheaves on a three-point space.

## Build and verify

The full guarded replay and six follow-up checks passed for v204 at `75d232cc374a9e8119348685464c75feb37c5bde`. Both independent whole-paper audits at that commit found no outstanding mathematical or formalization issues. [V204 replay](https://github.com/flengyel/CategoricalEssentialIncompleteness/tree/b30c4a1da5355827ef9d334f8883175ab592a547/docs/reviews/V204_WSL2_REPLAY/75d232cc374a9e8119348685464c75feb37c5bde) · [Independent audits](https://github.com/flengyel/CategoricalEssentialIncompleteness/tree/b30c4a1da5355827ef9d334f8883175ab592a547/docs/reviews/V204_WSL2_AUDITS/75d232cc374a9e8119348685464c75feb37c5bde)

The Lean project is in `Lean/`. Elan selects the pinned toolchain. The manuscript-only check runs from the repository root.

```bash
python3 scripts/verify.py --manuscript-only
```

[Manuscript manifest](MANUSCRIPT_CURRENT.json) · [TeX files](manuscript/latex)

[Software license](LICENSE) · [Manuscript terms](manuscript/NOTICE.md)
