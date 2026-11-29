# Copyediting findings on v111

Claude's three reports examine the 108-page manuscript at `53366ef`. Each reader covered a different part. Together they filed 179 findings, numbered separately within each report. All three readers resumed after the interruption and filed. The panel used one model and did not run a challenge round. [Original filings and coordinator's synthesis](https://github.com/flengyel/reciprocal-referee/tree/5dd266be33eb35e3b3090cbcc1be17f5f0c1662f/reviews/cei-v111-53366ef)

The author supplied [the ZIP containing the three filings](https://github.com/flengyel/reciprocal-referee/raw/main/reviews/cei-v111-53366ef-copy-check.zip), SHA-256 `034eb347932ec79f70327e9534f68022d2de775cb7f043324fce2e086b4c9e55`. All three reports and the synthesis in that archive match the files examined here byte for byte. The editors checked the proposed replacements against the manuscript as revised through `72e6c5c1`, retaining earlier corrections.

| Original filing | Findings | Dispositions |
|---|---:|---|
| writing-1 | 53 | [Preface through the opening of §6](writing-1.md) |
| writing-2 | 73 | [Arithmetic, interpretation and uniform theories](writing-2.md) |
| writing-3 | 53 | [Miller sequences, the three-point space and Appendices A–E](writing-3.md) |

The generic restriction idempotent completion is denoted by $\mathscr C$. The notation for the two signature coefficients is $\mathsf{Fun}_k,\mathsf{Rel}_k$. An overline marks restriction and an underline marks a numeral. The coproduct isomorphism on the Turing object is $\zeta$. The derivation carrier $D_{A,S}$ maps by its conclusion morphism to the sentence object. Its image is the generated theory. A code predicate for a derivation and a predicate for its provable conclusion are distinguished where both occur.

A separate [cross-check of the 179 dispositions](cross-check.md) reconciles the notation across all three filings and identifies the replacements that needed mathematical adjustment. Each of the 179 numbered items has a disposition.

The new [Proposition 4.9 and proof](../../../manuscript/latex/sections/03b-internal-adjunctions.tex) arose from the separate finite-support investigation. Its formalization status appears in the [numbered correspondence](../../../FORMALIZATION_STATUS_V111.md#section-4).

At `469a4188` a subsequent reader found one remaining occurrence of $b$ for the coproduct isomorphism $\zeta$ in the proof of Lemma 8.9. The proof now names both the Turing morphism and this isomorphism. Only p. 65 changed in the galley. The finding reset the count of clean editorial readings. [Reader’s report](reading-at-469a4188.md)

For the [successor at `ac4faf8c`](https://github.com/flengyel/CategoricalEssentialIncompleteness/commit/ac4faf8c50c0a9bba94b79222c46695bcf8d229d), `edition_second_reading` (OpenAI `gpt-6.1-sol`) checked the correction and [filed its report](successor-first-reading.md) before `zeta_second` (OpenAI `gpt-6.2-astra`) began the [second independent reading](successor-second-reading.md). Neither reader found a further required correction. A [separate notation check](renaming-verification.md) traces the renamed symbols through the surrounding definitions. These are editorial readings. Both reports describe which arguments and pages their readers checked. The complete formal count is 0/2.
