# Section 6, seventh reading

**No manuscript change.** The four independent readings found no incomplete or incorrect proof in the nine numbered results or the intervening constructions. The terminology, symbol introductions and references on pp. 31–45 support the arguments as written. [Reviewed manuscript at 81ace06d](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/81ace06d363bd84128665ccf00f392d67d7ac1c9/manuscript/latex/main.pdf#page=31)

| Result | Inference checked |
|---|---|
| Lemma 6.1 | The first successful search stage gives the least halting witness. Determinism identifies its output with that of any halting witness. Two uses of specialization account for the different pairings. |
| Lemma 6.2 | The selected graph implies the original relation and has the same existential domain. Provable functionality gives equality of the graphs in $T$. |
| Lemma 6.3 | An equalizing morphism factors through the common-output predicate. Searching the transpose of a provable surjection selects a section. For a monomorphism the kernel-pair projections prove the entire transpose functional. |
| Lemma 6.4 | PA induction supplies a sequence of witnesses for all entries of an internally finite list. With no disjuncts the test accepts precisely the empty list. |
| Proposition 6.5 | At a nullary constructor the parser preserves the entire preceding stack and appends one record. If the result is a singleton, the preceding stack and the preceding input prefix were empty. |
| Proposition 6.6 | The fold starts at the nil value over the chosen parameter. Each cons step stays in the same fiber. Induction in $T$ proves existence and uniqueness over every supported input. |
| Proposition 6.7 | Quantification over the substituted variable shields its occurrences. At any other binder the free-variable lists test for capture. The success and failure predicates are complements on the specified source. |
| Lemma 6.8 | A nullary node must carry a valid rule label. For positive arity the ordered child conclusions agree with the prescribed premises. The constructor preserves the root conclusion and the two tree–path maps are mutually inverse. |
| Theorem 6.9 | Taking the image of the conclusion morphism allows open intermediate formulas. Pulling that image back to sentences gives the least sentence theory containing the chosen axiom subobject. |

The unnumbered checks include graph congruence, isomorphism with the set presentation, the restriction identities, range agreement, partial pairing, copairing, the Turing morphism, zeros, and the partial-map span equivalence. The referee reading the original p. 646 of Di Paola and Montagna confirmed that the definition there applies to each consistent extension of PA. [Arithmetic and partial maps](first.md) · [Syntax and derivations](last.md) · [Independent mathematical reading](logic.md) · [Writing and notation](prose.md)

The concluding arithmetic application on p. 45 fixes an axiom predicate. Two predicates $P,Q$ representing the same external axiom set determine the same axiom subobject precisely when $T\vdash\forall z\,(\operatorname{Sent}(z)\to(P(z)\leftrightarrow Q(z)))$. They can agree in $\mathbb N$ and differ in a nonstandard model. The theorem asserts leastness for the chosen presentation. [Model-theoretic check](logic.md)

The independent spot check concerned uniqueness of partial pairing. A finite calculation also tested all 729 ordered pairs of partial maps from a three-element set to a two-element set. For each pair, exactly one of the 125 partial maps to the product satisfied both projection equations. The general proof uses totality of the projections and the provable inverse equations for numerical pairing. [Spot check](spot.md) · [Draw and report digests](draw.json) · [Frozen sources](SHA256SUMS)

Two fresh builds reproduced the 115-page PDF with SHA-256 e326b653d7edffb9debef6a5b76b8d1128bfef08c7c7ba6e7006967a563d3fd9. All 27 archive entries matched the committed sources. This is a manuscript review. The previously recorded Lean correspondence obligations retain their status, and no Lean replay was performed. [Manuscript receipt](../../V111_MANUSCRIPT_VERIFICATION.json) · [Section 6 correspondence](../../../FORMALIZATION_STATUS_V111.md#section-6)
