# Formalization correspondence for manuscript v205

The numbered statements and their Lean declarations agree with v204. The table below updates two entries in the v204 assertion ledger. The remaining entries retain their source line numbers. [Index of 79 results and three definitions](FORMALIZATION_STATUS_V204.md) · [V204 assertion ledger](docs/reviews/V204_WSL2_DEVELOPMENT/ASSERTION_CORRESPONDENCE.json.gz)

| Passage and ledger entry | Correction |
| --- | --- |
| [§2.2, A0349](manuscript/latex/sections/02-categorical-preliminaries.tex#L209) | Di Paola and Heller name the weak axiom of choice in Definition 6.4, p. 613. Heller gives the formulation in terms of sections of partial monomorphisms in §6, p. 1261. |
| [Theorem 10.5, A2743](manuscript/latex/sections/09-three-point-space.tex#L569-L570) | The pullback would separate the idempotents in the ambient category. [§10.1](manuscript/latex/sections/09-three-point-space.tex#L188-L196) establishes their inseparability there by Corollary 3.3 and fullness. |

Appendix E links to the same 34 Lean source ranges at the commit registered for v204, `707e2324aa4c2fb6a75b7607a3f4395ab72df8b4`. The WSL2 replay and both independent reports apply to that commit. Verification for v205 covers the manuscript and its proof citations. [Registration](docs/palomar/PALOMAR-2026-11-22-000009-v4/registered-entry.json) · [V204 replay](docs/reviews/V204_WSL2_REPLAY/707e2324aa4c2fb6a75b7607a3f4395ab72df8b4/) · [V204 reports](docs/reviews/V204_WSL2_AUDITS/707e2324aa4c2fb6a75b7607a3f4395ab72df8b4/) · [V205 manuscript check](docs/V205_MANUSCRIPT_VERIFICATION.json)
