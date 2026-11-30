# Findings on Section 6

All nine numbered results hold under their stated hypotheses. The passage that concludes that $S_T$ is a recursion category should specify an index whose graph PA proves empty. The proof of Theorem 6.9 should identify the given axiom inclusion in the nullary rule. Both changes preserve the construction for every consistent extension $T$ of PA.

## Suggested changes

**1. The zero morphism and the coding isomorphism (p. 34, after Lemma 6.1).** A program's behavior on standard inputs does not in general determine its class in $S_T$. Suppose PA is consistent and take the consistent theory $T=\mathrm{PA}+\neg\mathrm{Con}(\mathrm{PA})$. Let $b(x)$ search for a PA proof of $0=1$ and return $x$ if it finds one. The program diverges on every standard input, yet $T$ proves its graph equivalent to $y=x$. Thus $[b]_T=1_\omega$. The product of this morphism with $1_\omega$ is an identity. Choose an unconditional loop for zero and distinguish the identity program from its equivalence class. The conclusion that $S_T$ is a recursion category follows. (M/F1–F2, R/F1, W/F1.)

> With types $X\rightharpoonup\omega$ and $\omega\rightharpoonup X$, the identity program $i$ computes $\gamma_X$ and $\gamma_X^{-1}$ on the decoded sets. Its two classes are inverse by the composition equation. Take an unconditional loop as the zero program in each hom-set. PA proves its graph empty, so the composition and product equations give absorption and $f\times0=0$.

**2. The arbitrary axiom subobject (p. 43, Theorem 6.9).** The proof says the premise and conclusion maps are composites of constructors and substitution. Its nullary conclusion also uses the chosen nonlogical axioms. For example, in the same arithmetic signature, two maps from $1$ can select two different sentence codes. These choices give different nullary conclusions while leaving the syntax fixed. Appendix A.5 contains the correct formula. Use it in the proof. (R/F2, W/F2.)

> The nullary conclusion is $q_0=[\lambda,ji_A]:L+A\to\mathrm{Fm}$, where $\lambda$ gives the logical axiom schemes and $j:S\hookrightarrow\mathrm{Fm}$ includes the sentences. The remaining rule maps are the projections and syntax morphisms of Appendix A.5.

**3. Reconstructing derivations (pp. 42–43, Lemma 6.8).** In the inverse to the path encoding, replace “the sequence of rule labels” by “the sequence of rule instances $(n,r)$, with their arities.” The same number $r$ can belong to two different rule predicates. If every rule object is the singleton predicate $r=0$, arity sequences $(0,1,1)$ and $(0,0,2)$ have the same three numerical labels and describe different trees. The code already records $n$. (M/F3.)

In the paragraph defining the conclusion index $e_c$, the validating sequence in $P(d)$ supplies the root output. Thus PA proves $P(d)\leftrightarrow\exists z\,G_{e_c}(d,z)$. The $T$-provable support of each $v_n$ places that output in the chosen carrier $F'$. These are the two conditions for the total conclusion morphism on the split object. (W/F3.)

**4. Scope of the comparison with the primed systems (p. 33).** The cited failure of composition applies to consistent **c.e.** extensions of PA. End the paragraph with the quantified assertion so that “these primed systems” does not refer back to all consistent extensions allowed at the opening of Section 6. For $T=\operatorname{Th}(\mathbb N)$, pointwise provable equality agrees with extensional equality on standard partial functions and is a congruence. (W/F4.)

## Numbered results and the dependence on the base theory

| Result | What the proof establishes |
|---|---|
| Lemma 6.1 | Recoding the interpreter input and specializing twice give the PA-provable universal and parameter equations for the chosen product pairing. Searching for two compatible traces gives composition. |
| Lemma 6.2 | PA proves that search returns a witness exactly when a witness exists. If $T$ proves uniqueness of the output, $T$ identifies the whole graph with the original relation. |
| Lemma 6.3 | Provably total functional relations present total morphisms between split predicates. Searching a transposed graph splits provable surjections and gives a partial inverse to each monomorphism. Image factorization, kernel pairs, and the parity decomposition establish regularity and disjoint stable coproducts. |
| Lemma 6.4 | Induction in PA collects witnesses for the entries of a coded sequence, including sequences of nonstandard length in models of PA. The resulting membership condition is $\Sigma_1$. |
| Proposition 6.5 | Recording and erasing parser stacks gives inverse algebra morphisms between words and paths. Parameterized lists from Proposition 6.6 supply the initial path algebra from Appendix A.1. |
| Proposition 6.6 | A sequence of values and computation witnesses represents the list fold for an arbitrary algebra over $P$. Induction in $T$ proves totality and uniqueness in the fiber, using the given algebra operations there. Its proof is independent of Proposition 6.5. |
| Proposition 6.7 | Recursion through named syntax codes gives free variables and substitution. The binder case uses the original body when the binder is the substituted variable. The two success-tag predicates are complements relative to the specified source. |
| Lemma 6.8 | A finite record of conclusions and witnesses defines a $\Sigma_1$ carrier for derivations. The encoding and decoding respect rule constructors. The path algebra's unique fold gives the unique fold on codes. |
| Theorem 6.9 | The regular image of the conclusion morphism is the least rule-closed formula subobject containing the axioms. Pullback along the sentence inclusion gives the generated sentence theory. Splitting the partial identity for $\operatorname{Sent}\land\operatorname{Der}_A$ represents that theory. |

## Independent readings and resolution

M and R each answered all twelve [assigned questions](assignment.md). W checked the exposition and proof dependencies of all nine numbered results in both Section 6 source files, including the uses of Appendix A. The [M initial report](m-initial.md), [R initial report](r-initial.md), and [W initial report](w-initial.md) preserve their readings. The [sources](sources.md) include direct checks of Montagna, Di Paola–Montagna, Robinson–Rosolini and Maietti, and the author's source for the primed comparison.

R initially voted that the section needed clarification only. In the exchange, R accepted that choosing an index that merely diverges externally does not justify its use as the zero of the syntactic category. R also agreed that the description of the nullary rule omits a separate input. M and W each accepted the disposition of their challenge. The final votes were 3–0 for local mathematical correction and 3–0 for material clarification. No numbered statement requires a change. All seats completed each assigned stage. The temporary interruption was resolved and incurred no deduction. [M's exchange](m-replies.md) · [R's dispositions](r-replies.md) · [W's exchange](w-replies.md)

The [uniform draw](draw.json) selected question 10. An independent fourth reader built a certificate for each derivation and decorated it with values in an arbitrary target algebra. Induction in the base theory proves that the resulting fold is a morphism over the conclusion object and that it is unique. This agrees with all three initial readings of Lemma 6.8. [Independent derivation](spot.md)
