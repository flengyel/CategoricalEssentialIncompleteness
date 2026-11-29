# Logical consequence and essential incompleteness in recursion categories

**Florian Lengyel** · Manuscript v111 · 29 November 2026

[Read the paper (PDF)](manuscript/logical_consequence_and_essential_incompleteness_v111.pdf) · [Download the LaTeX source (ZIP)](manuscript/logical_consequence_v111_source.zip)

[Manuscript handoff](docs/CODEX_MANUSCRIPT_V111_HANDOFF.md) · [Current WSL2 instructions](docs/CODEX_WSL2_CURRENT.txt)

## Reading the Lean proofs

Appendix E connects seven worked arguments to their Lean declarations. The correspondence table covers the paper’s 79 numbered results and three numbered definitions. The Lean proof of the free first-order adjunction uses the initial syntax and derivation algebras. Appendix A.1 proves in the manuscript that the existence of these algebras for all atom objects is equivalent to the parameterized-list hypothesis of Theorem 4.7. Both directions of this equivalence and the finite truth-table argument in Proposition 4.9 remain to be formalized. [Appendix E](manuscript/latex/appendices/e-reading-lean-proofs.tex) · [Correspondence by theorem](FORMALIZATION_STATUS_V111.md#numbered-statements) · [Lean sources](Lean/CategoricalEssentialIncompleteness/)

[Development of the manuscript](docs/DEVELOPMENT_RECORD.md)

## Abstract

In their 1987 paper *Dominical categories: recursion theory without elements*, Robert A. Di Paola and Alex Heller introduced recursion categories as the setting for an algebraization of generalized incompleteness. They reserved the algebraization for subsequent work. This monograph aims to realize their objective. Instead of representing computable functions in a given theory, we begin with a recursion category and construct, under additional hypotheses, first-order theories internal to its restriction idempotent completion. Suppose the subobjects represented by a disjoint pair of restriction idempotents generate a consistent theory. That theory is essentially incomplete, meaning that it has no complete consistent internal extension in its language, exactly when the pair is inseparable. It is also initial among consistent theories with an assignment of sentences that are provable on the first subobject and refutable on the second. These initial theories assemble into a left adjoint to the functor taking a theory to its theorem and refutation subobjects. For each of three recursion categories, we construct a consistent, essentially incomplete theory internal to its restriction idempotent completion. The examples use Montagna's syntactic category for Peano arithmetic (assuming that Peano arithmetic is consistent), uniform oracle computation from all binary representations of a fixed Miller sequence, and cosheaves on a three-point space.

## Build and verify

Lemma 6.4 applies to an arbitrary binary $\Sigma_1$ formula and a fixed finite family of unary $\Sigma_1$ formulas. The application uses the primitive-recursive program that reads constructor numbers from parsed words. The full v111 WSL2 replay and official Comparator preflight remain pending. [Verification record](docs/CODEX_MANUSCRIPT_V111_HANDOFF.md)

The Lean project is in `Lean/`. Elan selects the pinned toolchain. From the repository root, run the manuscript check or the full Lean build, statement checks and transitive axiom audit.

```bash
python3 scripts/verify.py --manuscript-only
bash scripts/verify-wsl.sh
```

For a fresh Linux or WSL2 checkout with Elan installed, `bash scripts/setup-wsl.sh` installs the pinned toolchain, fetches the Mathlib cache and runs the verification. [Manuscript manifest](MANUSCRIPT_CURRENT.json) · [LaTeX build instructions](manuscript/latex/README.md#build)

[Software license](LICENSE) · [Manuscript terms](manuscript/NOTICE.md)
