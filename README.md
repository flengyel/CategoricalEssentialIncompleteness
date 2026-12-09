# Logical consequence and essential incompleteness in recursion categories

**Florian Lengyel** · Manuscript v205 · 8 December 2026

[Read the paper (PDF)](manuscript/logical_consequence_and_essential_incompleteness_v205.pdf) · [Download the LaTeX source (ZIP)](manuscript/logical_consequence_v205_source.zip)

The Palomar publication in this repository includes the v204 PDF and its 26 TeX sources. [Publication tree](https://github.com/flengyel/CategoricalEssentialIncompleteness/tree/cei-manuscript-v204-palomar) · [Manuscript permission](manuscript/NOTICE.md)

[Changes in v205](FORMALIZATION_STATUS_V205.md) · [Current WSL2 instructions](docs/CODEX_WSL2_CURRENT.txt)

## Reading the Lean proofs

Appendix E follows seven arguments into their Lean proofs. The correspondence table indexes all 79 numbered results and three numbered definitions. [Appendix E](manuscript/latex/appendices/e-reading-lean-proofs.tex) · [Correspondence](FORMALIZATION_STATUS_V205.md)

The registered challenge uses `IsNullaryCalculus` as a hypothesis. Its definition appears in the solution. [Challenge](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/707e2324aa4c2fb6a75b7607a3f4395ab72df8b4/Lean/CEIPalomar/Challenge.lean) · [Definition in the solution](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/707e2324aa4c2fb6a75b7607a3f4395ab72df8b4/Lean/CEIPalomar/Solution.lean#L42-L44)

[Development of the manuscript](docs/DEVELOPMENT_RECORD.md)

## Abstract

In their 1987 paper *Dominical categories: recursion theory without elements*, Robert A. Di Paola and Alex Heller introduced recursion categories as the setting for an algebraization of generalized incompleteness. They reserved the algebraization for subsequent work. This monograph aims to realize their objective. Instead of representing computable functions in a given theory, we begin with a recursion category and construct, under additional hypotheses, first-order theories internal to its restriction idempotent completion. Suppose the subobjects represented by a disjoint pair of restriction idempotents generate a consistent theory. That theory is essentially incomplete, meaning that it has no complete consistent internal extension in its language, exactly when the pair is inseparable. It is also initial among consistent theories with an assignment of sentences that are provable on the first subobject and refutable on the second. These initial theories assemble into a left adjoint to the functor taking a theory to its theorem and refutation subobjects. For each of three recursion categories, we construct a consistent, essentially incomplete theory internal to its restriction idempotent completion. The examples use Montagna's syntactic category for Peano arithmetic (assuming that Peano arithmetic is consistent), uniform oracle computation from all binary representations of a fixed Miller sequence, and cosheaves on a three-point space.

## Build and verify

The full guarded replay and six follow-up checks passed for v204 at `707e2324aa4c2fb6a75b7607a3f4395ab72df8b4`. Both independent whole-paper audits at that commit found no outstanding mathematical or formalization issues. [V204 replay](docs/reviews/V204_WSL2_REPLAY/707e2324aa4c2fb6a75b7607a3f4395ab72df8b4/) · [Independent audits](docs/reviews/V204_WSL2_AUDITS/707e2324aa4c2fb6a75b7607a3f4395ab72df8b4/)

The Lean project is in `Lean/`. Elan selects the pinned toolchain. The manuscript-only check runs from the repository root.

```bash
python3 scripts/verify.py --manuscript-only
```

[Manuscript manifest](MANUSCRIPT_CURRENT.json) · [LaTeX build instructions](manuscript/latex/README.md#build)

[Software license](LICENSE) · [Manuscript terms](manuscript/NOTICE.md)
