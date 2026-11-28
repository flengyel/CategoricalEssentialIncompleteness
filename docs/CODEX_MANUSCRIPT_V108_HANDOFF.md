# Manuscript v108

Section 1.5.3 (pp. 9–10) compares the vertexwise interpretation in Proposition 10.8 with Boolean normal forms over $\mathsf{Jan}$, Jeřábek’s conservative translations and finite-domain grounding. The three comparisons are documented in the [correspondence](../FORMALIZATION_STATUS_V108.md#sections-1-and-8). All 77 numbered result statements, three numbered definitions and the proof environments match v107. The edition includes the general §2.1 Lean proof introduced at [750ec10](https://github.com/flengyel/CategoricalEssentialIncompleteness/commit/750ec100f8e37c93e93411f91723b725ff8bd702).

## WSL2 verification

Fetch `origin/cei-manuscript-v108`, record its full commit SHA and run all checks in a clean detached worktree at that SHA. The manuscript-only check is `python3 scripts/verify.py --manuscript-only`. For a verification of record, use the [WSL2 procedure](CODEX_WSL2_PALOMAR_SUBMISSION.md) for the full replay, both independent whole-paper readings and the official full Comparator preflight. Include the represented-subobject correspondence and its local surjectivity condition at the fixed object in the readings of §2.1. The [v107 receipt](V107_WSL2_LEAN_VERIFICATION.md) covers its named SHA.

| v108 artifact or passage | Value |
|---|---|
| [Manuscript PDF](../manuscript/logical_consequence_and_essential_incompleteness_v108.pdf) | 107 pages, SHA-256 `217579ecf67661086404630871e9cd2a91a9e7c6067dfc69f9bde5c9b8bf30a7` |
| [Source archive](../manuscript/logical_consequence_v108_source.zip) | SHA-256 `8fa5691093d781e32b930e8814a77375adc499763c4f963671eac489e63352d3` |
| Theorem 4.7 | pp. 22–24, initiality clause p. 23 |
| Corollary 4.8 | p. 24, including the Boolean assignment |
| Lemma 8.9 | p. 64 |

The [metadata](../Lean/formalization.yaml) cites the PDF on the edition branch. Check its parsed description against [the approved Palomar abstract and selection paragraph](PALOMAR_ABSTRACT.txt). The SHA-256 of that text without its final newline is `93bfd976d844fefaece566254ab9db6e30b230e98836a947397d74f3b21f8dd6`. Check the pinned renderer’s “Notes from the statement file” separately against the opening module comment of [Challenge.lean](../Lean/CEIPalomar/Challenge.lean), expected SHA-256 `e12cd7d9831f1e91a6ead9803514ccda083a4ed936c4db3be42090818b86339e`.

The previous private-intake instruction named v107 at `569f67d655e9c7024a0b6637ca707d43ac745bd4`. Private intake for v108 awaits the author’s selection of its commit.
