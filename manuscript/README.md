# Logical consequence and essential incompleteness in recursion categories

**Florian Lengyel** · Manuscript v205 · 8 December 2026

[Read the PDF](logical_consequence_and_essential_incompleteness_v205.pdf) · [Download the complete LaTeX source](logical_consequence_v205_source.zip)

The paper has ten sections and five appendices. Appendix E follows seven arguments into their Lean proofs. The correspondence table covers 79 numbered results and three numbered definitions and links each to its proof evidence. [Appendix E](latex/appendices/e-reading-lean-proofs.tex) · [Changes to the correspondence in v205](../FORMALIZATION_STATUS_V205.md) · [Numbered statements and Lean declarations](../FORMALIZATION_STATUS_V204.md#numbered-statements)

## Build the PDF

The source ZIP extracts to `latex/`. From that directory, run

```bash
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

The output is `main.pdf`. [LaTeX entry point](latex/main.tex) · [Sections and appendices](latex/README.md#files) · [Manuscript terms](NOTICE.md)
