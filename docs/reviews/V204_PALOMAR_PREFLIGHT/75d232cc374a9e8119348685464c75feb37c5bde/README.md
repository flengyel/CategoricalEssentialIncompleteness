# CEI v204 Palomar preflight

The official full preflight passed for manuscript v204 at `75d232cc374a9e8119348685464c75feb37c5bde`, under the existing entry `PALOMAR-2026-11-22-000009`. Comparator accepted the three configured theorems and the auxiliary definition. The mechanical report records 0 errors and 0 warnings. [GitHub run](https://github.com/flengyel/CategoricalEssentialIncompleteness/actions/runs/47479797000) · [Official mechanical report](mechanical-report.json) · [Local comparison with the release source](verified.json)

| Release | Value |
| --- | --- |
| Repository | [flengyel/CategoricalEssentialIncompleteness](https://github.com/flengyel/CategoricalEssentialIncompleteness) |
| Source commit | [`75d232cc374a9e8119348685464c75feb37c5bde`](https://github.com/flengyel/CategoricalEssentialIncompleteness/commit/75d232cc374a9e8119348685464c75feb37c5bde) |
| Permanent tag | [`cei-v204-palomar-v4`](https://github.com/flengyel/CategoricalEssentialIncompleteness/tree/cei-v204-palomar-v4), annotated tag object `33e9e770533dd97f5c06a0340142843ca9bb5da3` |
| Edition branch | [`cei-manuscript-v204`](https://github.com/flengyel/CategoricalEssentialIncompleteness/tree/cei-manuscript-v204), checked at `75d232cc374a9e8119348685464c75feb37c5bde` |
| Project and toolchain | `Lean`, `leanprover/lean4:v4.35.0-rc2` |
| Comparator configuration | [Lean/comparator.json](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/75d232cc374a9e8119348685464c75feb37c5bde/Lean/comparator.json) |
| Formalization metadata | [Lean/formalization.yaml](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/75d232cc374a9e8119348685464c75feb37c5bde/Lean/formalization.yaml) |
| Responsible author and maintainer | Florian Lengyel |
| Execution profile | `palomar-standard-v1` |
| Mechanical report SHA-256 | `d3fcd43cc4f271e549629051afe5585b2ffd024b7aaa094ded9f095a7d6e8503` |
| Downloaded GitHub ZIP SHA-256 | `aa1a72be5cb0906fa06cd8123126b81d074beec52b7cc02a134a7eab450cb578` |

The configured theorems are `CEIPalomar.essential_incomplete_iff_inseparable`, `CEIPalomar.boolean_assignment` and `CEIPalomar.exists_inseparable_example`. The definition is `CEIPalomar.IsNullaryCalculus`. The allowed axioms are `propext`, `Quot.sound` and `Classical.choice`. The source check matches the report’s hashes for both Lean modules, the configuration and the metadata to the candidate’s Git blobs. [Checked declarations and kernel results](verified.json) · [Public interface and source scan](source-interface.json)

The release workflow and its `pipeline_commit` both pin the official pipeline to `351a8fde2398f75215fc3e4ada37061d0ef4f151`. Its upstream HEAD at the release check was `c24b5f1d249c7ada417b13c4875b126a40b693eb`. The newer source-origin check covers the solution module as well as the challenge module. Both are tracked under `Lean/CEIPalomar/`, and none of the 16 pinned dependencies supplies that namespace. [Workflow at the tag](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/75d232cc374a9e8119348685464c75feb37c5bde/.github/workflows/palomar-preflight.yml) · [Upstream change](https://github.com/PalomarRegistry/PalomarSubmission/commit/b033a85cce626227e41d89f6b98412923c8b585c) · [Module provenance](module-provenance.json)

The PDF, source archive, 205-word abstract and Preface were checked against the manuscript manifest and metadata. Each of the 34 proof citations in Appendix E resolves to its checked source range on the v204 edition branch. The registry’s published history at preflight listed versions 1–3, with v3 at `efda31344ec6420142468ab28af9d96deab571e7`. [Manuscript artifacts](manuscript-artifacts.json) · [Public edition and cited ranges](published-edition.json) · [Public version history](entry-versions.json)

The native WSL2 receipt at this SHA has SHA-256 `0f0fa2dd8763c8619e1fd1f76c7e4c6df52453a1c7836234420a64cdd1e3ff25`. Both independent whole-paper reports on this revision found zero mathematical errors, ambiguities, Lean omissions, proof gaps or unchecked passages. [Native kernel receipt](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/70c66f1bbc4d66d3e59c1fba3546e0f0736e449d/docs/reviews/V204_WSL2_REPLAY/75d232cc374a9e8119348685464c75feb37c5bde/README.md) · [First audit](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/1f11212ce375edbbdbf4921f037b506d367916b8/docs/reviews/V204_WSL2_AUDITS/75d232cc374a9e8119348685464c75feb37c5bde/reader-1.md) · [Second audit](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/1f11212ce375edbbdbf4921f037b506d367916b8/docs/reviews/V204_WSL2_AUDITS/75d232cc374a9e8119348685464c75feb37c5bde/reader-2.md) · [Whole-paper correspondence](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/75d232cc374a9e8119348685464c75feb37c5bde/FORMALIZATION_STATUS_V204.md)
