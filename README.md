# Logical consequence and essential incompleteness in recursion categories

**Florian Lengyel** · Manuscript v111 · 28 November 2026

[Read the paper (PDF)](manuscript/logical_consequence_and_essential_incompleteness_v111.pdf) · [Download the LaTeX source (ZIP)](manuscript/logical_consequence_v111_source.zip)

[Manuscript handoff](docs/CODEX_MANUSCRIPT_V111_HANDOFF.md) · [Current WSL2 instructions](docs/CODEX_WSL2_CURRENT.txt)

## Reading the Lean proofs

Appendix E connects seven worked arguments to their Lean declarations. The correspondence table covers the paper’s 79 numbered results and three numbered definitions. Proposition 4.9 has a paper proof in Appendix §A.7 and a partial Lean formalization. [Appendix E](manuscript/latex/appendices/e-reading-lean-proofs.tex) · [Correspondence by theorem](FORMALIZATION_STATUS_V111.md#numbered-statements) · [Lean sources](Lean/CategoricalEssentialIncompleteness/)

[Development of the manuscript](docs/DEVELOPMENT_RECORD.md)

## Abstract

Di Paola and Heller gave an element-free algebraic formulation of recursion theory and sought an algebraization of Gödel's generalized incompleteness theorem in the recursion categories they defined. We provide such an algebraization. The usual approach represents computable functions in a given formal theory. We reverse this order and begin with a recursion category, where Di Paola and Heller's diagonal construction can produce an inseparable pair of restriction idempotents from a Turing morphism. A disjoint pair on one object specifies which propositional atoms to assert and which to refute. Under additional hypotheses these axioms generate a first-order theory in the restriction idempotent completion. On pairs generating consistent theories, this construction is left adjoint to the functor assigning to each consistent theory its subobjects of provable and refutable sentences. A consistent theory so generated is essentially incomplete (has no complete consistent internal extension in its language) exactly when its pair is inseparable. The applications concern Montagna's syntactic category for Peano arithmetic (assuming its consistency), uniform computation from all binary representations of a Miller sequence, and diagrams of computably enumerable sets presenting cosheaves on a three-point space.

## Build and verify

Lemma 6.4 applies to an arbitrary binary $\Sigma_1$ formula and a fixed finite family of unary $\Sigma_1$ formulas. The application uses the primitive-recursive program that reads constructor numbers from parsed words. The full v111 WSL2 replay and official Comparator preflight remain pending. [Verification record](docs/CODEX_MANUSCRIPT_V111_HANDOFF.md)

The Lean project is in `Lean/`. Elan selects the pinned toolchain. From the repository root, run the manuscript check or the full Lean build, statement checks and transitive axiom audit.

```bash
python3 scripts/verify.py --manuscript-only
bash scripts/verify-wsl.sh
```

For a fresh Linux or WSL2 checkout with Elan installed, `bash scripts/setup-wsl.sh` installs the pinned toolchain, fetches the Mathlib cache and runs the verification. [Manuscript manifest](MANUSCRIPT_CURRENT.json) · [LaTeX build instructions](manuscript/latex/README.md#build)

[Software license](LICENSE) · [Manuscript terms](manuscript/NOTICE.md)
