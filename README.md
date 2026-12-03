# Logical consequence and essential incompleteness in recursion categories

**Florian Lengyel** · Manuscript v199 · 3 December 2026

[Read the paper (PDF)](manuscript/logical_consequence_and_essential_incompleteness_v199.pdf) · [Download the LaTeX source (ZIP)](manuscript/logical_consequence_v199_source.zip)

[Manuscript handoff](docs/CODEX_MANUSCRIPT_V199_HANDOFF.md) · [Current WSL2 instructions](docs/CODEX_WSL2_CURRENT.txt)

## Reading the Lean proofs

Appendix E follows seven arguments into their Lean proofs. The correspondence table indexes all 79 numbered results and three numbered definitions. The WSL2 replay of the v197 proof sources passed all 2,644 commands. Version 199 states the literature comparisons in their respective languages, gives the arithmetic definitions of the computation test and output, and specifies the presentation to which effective extensibility applies. [Appendix E](manuscript/latex/appendices/e-reading-lean-proofs.tex) · [Correspondence](FORMALIZATION_STATUS_V199.md) · [Review of the revised passages](docs/reviews/V199_REVISED_PASSAGES/README.md)

[Development of the manuscript](docs/DEVELOPMENT_RECORD.md)

## Abstract

In their 1987 paper *Dominical categories: recursion theory without elements*, Robert A. Di Paola and Alex Heller introduced recursion categories as the setting for an algebraization of generalized incompleteness. They reserved the algebraization for subsequent work. This monograph aims to realize their objective. Instead of representing computable functions in a given theory, we begin with a recursion category and construct, under additional hypotheses, first-order theories internal to its restriction idempotent completion. Suppose the subobjects represented by a disjoint pair of restriction idempotents generate a consistent theory. That theory is essentially incomplete, meaning that it has no complete consistent internal extension in its language, exactly when the pair is inseparable. It is also initial among consistent theories with an assignment of sentences that are provable on the first subobject and refutable on the second. These initial theories assemble into a left adjoint to the functor taking a theory to its theorem and refutation subobjects. For each of three recursion categories, we construct a consistent, essentially incomplete theory internal to its restriction idempotent completion. The examples use Montagna's syntactic category for Peano arithmetic (assuming that Peano arithmetic is consistent), uniform oracle computation from all binary representations of a fixed Miller sequence, and cosheaves on a three-point space.

## Build and verify

The latest complete kernel receipt is for v197 at `dd149268`. The v199 handoff records the manuscript checks and the evidence required for whole-paper sign-off. [Verification record](docs/CODEX_MANUSCRIPT_V199_HANDOFF.md)

The Lean project is in `Lean/`. Elan selects the pinned toolchain. The manuscript-only check runs from the repository root.

```bash
python3 scripts/verify.py --manuscript-only
```

[Manuscript manifest](MANUSCRIPT_CURRENT.json) · [LaTeX build instructions](manuscript/latex/README.md#build)

[Software license](LICENSE) · [Manuscript terms](manuscript/NOTICE.md)
