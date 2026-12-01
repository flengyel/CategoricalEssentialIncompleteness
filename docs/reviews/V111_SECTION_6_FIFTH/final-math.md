# Final mathematical review of Section 6

**Accepted.** All nine results and the intervening constructions hold on the revised sources. I checked the changes against commit `19563c89bb875b4f11f354296bc129912ea47717`.

In 6.3, for an equalizing map Λ and a value x of Λ(a), totality supplies a value y of Γ(x). Equality of composites supplies a possibly different preimage x′ with Δ(x′,y). Functionality of Λ identifies x′ with x. The inclusion of the equalizer is monic, which proves uniqueness of the factorization. For a surjection ε, the search has the full domain of the transposed relation and returns a genuine preimage. Totality on the target then gives a section even when there are several preimages. For a monomorphism, equality of its kernel-pair projections proves the injectivity needed to represent the entire transpose.

In 6.9, the revised projections send a rule label (φ,ψ) to the two premises φ and φ⇒ψ and the conclusion ψ. Restricting the conclusion graph to sentences gives the range Sent∧Der. The arithmetic specialization fixes numerical variable names and a c.e. set of axiom sentences coded in the same syntax. Standard correctness of the chosen axiom predicate suffices for this example: the least internal sentence theory is generated from that particular presentation.

I also checked PA-provable evaluation and selection (6.1–6.2), finite witness coding (6.4), record parsing and initiality in the parameter slices (6.5–6.6), binding and capture (6.7), and typed derivation trees including nullary rules (6.8). The changes preserve inputs, conclusions, and the stated hypotheses.

| File | Verified SHA-256 |
| --- | --- |
| `05-syntactic-recursion-category.tex` | `8011f084ab0f19669b24bd82fa0e3269855c5cd2051a373997cefc410b8350e9` |
| `05a-internal-syntax.tex` | `6e5339579a4a00dff535e8c237b32dad6bf6de4ee8ff70a7b2c2f7f16b6a4819` |

Signed by the independent mathematical reader, Codex (`five_adversary`).
