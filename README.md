# Logical consequence and essential incompleteness in recursion categories

**Florian Lengyel** · Manuscript v111 · 28 November 2026

[Read the paper (PDF)](manuscript/logical_consequence_and_essential_incompleteness_v111.pdf) · [Download the LaTeX source (ZIP)](manuscript/logical_consequence_v111_source.zip)

[Manuscript handoff](docs/CODEX_MANUSCRIPT_V111_HANDOFF.md) · [Current WSL2 instructions](docs/CODEX_WSL2_CURRENT.txt)

## Reading the Lean proofs

Appendix E connects seven worked arguments to their Lean declarations. The correspondence table covers the paper’s 79 numbered results and three numbered definitions. Proposition 4.9 has a paper proof in Appendix §A.7 and a partial Lean formalization. [Appendix E](manuscript/latex/appendices/e-reading-lean-proofs.tex) · [Correspondence by theorem](FORMALIZATION_STATUS_V111.md#numbered-statements) · [Lean sources](Lean/CategoricalEssentialIncompleteness/)

[Development of the manuscript](docs/DEVELOPMENT_RECORD.md)

## Abstract

Di Paola and Heller sought an algebraization of generalized incompleteness and proved a diagonal inseparability theorem. We give such an algebraization. Instead of beginning with a theory and representing its computable functions, we begin with a recursion category and construct, under additional hypotheses, internal first-order theories in its restriction idempotent completion. Among disjoint pairs $(a,b)$ of restriction idempotents generating consistent theories $T_{a,b}$, exactly the inseparable pairs generate essentially incomplete ones: theories with no complete consistent internal extension in their language. A comparison theorem for range functors gives conditions for the diagonal pair of a Turing morphism to be inseparable. We use such pairs to give a categorical form of Smullyan's criterion. If a predicate $H$ strongly separates a recursively inseparable pair in a consistent theory and the code of $H(n)$ is computable from $n$, the theorem and refutation codes are recursively inseparable. For $(a,b)$ on an object $X$ of propositional atoms, a consistent $T_{a,b}$ with its atom constructor is initial among consistent theories with a sentence assignment on $X$ sending $a$ into theorems and $b$ into refutations. Each such assignment extends to a unique translation from $T_{a,b}$. The construction is left adjoint to the functor giving theorem and refutation subobjects. For inseparable pairs, any consistent theory receiving such a translation is essentially incomplete. A theory defines a recursion category over its theorem object. Under further hypotheses, a consistent theory is essentially incomplete exactly when its constant family in that category's completion is. If PA is consistent, the diagonal pair in Montagna's $S_{\mathrm{PA}}$ generates a consistent, essentially incomplete theory. We obtain such theories from uniform computation on binary representations of a Miller sequence and from diagrams of c.e. sets presenting cosheaves on a three-point space.

## Build and verify

Lemma 6.4 applies to an arbitrary binary $\Sigma_1$ formula and a fixed finite family of unary $\Sigma_1$ formulas. The application uses the primitive-recursive program that reads constructor numbers from parsed words. The full v111 WSL2 replay and official Comparator preflight remain pending. [Verification record](docs/CODEX_MANUSCRIPT_V111_HANDOFF.md)

The Lean project is in `Lean/`. Elan selects the pinned toolchain. From the repository root, run the manuscript check or the full Lean build, statement checks and transitive axiom audit.

```bash
python3 scripts/verify.py --manuscript-only
bash scripts/verify-wsl.sh
```

For a fresh Linux or WSL2 checkout with Elan installed, `bash scripts/setup-wsl.sh` installs the pinned toolchain, fetches the Mathlib cache and runs the verification. [Manuscript manifest](MANUSCRIPT_CURRENT.json) · [LaTeX build instructions](manuscript/latex/README.md#build)

[Software license](LICENSE) · [Manuscript terms](manuscript/NOTICE.md)
