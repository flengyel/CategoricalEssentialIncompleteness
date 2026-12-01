# Section 6, sixth reading

All nine numbered results hold. The revisions explain how two spans represent the same partial morphism, why a derivation constructor is a morphism in the slice over the formula object, and how projection identifies the sentence-derivation pullback with a predicate on proof codes. The distinction between the manuscript’s list coding and Lean’s is already visible on a singleton. [Starting revision](https://github.com/flengyel/CategoricalEssentialIncompleteness/tree/3608abf4a7a1813f587ba11b6f0624df4b0a2336) · [Revised manuscript, pp. 31–45](../../../manuscript/latex/main.pdf)

## Proofs and notation

| Result | Argument examined and disposition |
|---|---|
| Lemma 6.1 | Least-stage search gives a single trace value. To recover the output of an arbitrary halting witness from the least witness one uses determinism. Both specialization equations and the quotient composition law use uniform provability. |
| Lemma 6.2 | Search chooses a value on the entire existential domain of a relation. A proof of functionality in $T$ identifies its graph with the whole relation. |
| Lemma 6.3 | The predicate presentation gives finite limits, regular images, split regular epimorphisms and partial inverses of monomorphisms. For the span representing a partial morphism $f$, its first leg splits $\bar f$ and its second leg is the restriction of $f$ to that splitting. These equations identify both legs of any other representing span up to isomorphism. |
| Lemma 6.4 | Induction in PA collects witnesses along an internally finite list. Every nonzero number $w$ decodes into a unique head and a tail smaller than $w$, so every input number is a sequence code. |
| Proposition 6.5 | Reading off the constructors of a path and restoring the stack at each constructor give inverse morphisms that commute with the term and formula constructors. The explicit forward reference to the independent list construction in 6.6 suffices. |
| Proposition 6.6 | The predicate for a list over $B$ now reads $\forall i<\operatorname{len}(w)\,B(w_i)$. The right fold uses the nil and cons morphisms in the fiber over each parameter. Their totality and the uniqueness of each value suffice even for a target algebra with no primitive-recursive operations. |
| Proposition 6.7 | At a quantifier the binding variable and the free-variable lists determine whether substitution is possible. The two return tags present complementary subobjects on triples belonging to the source. |
| Lemma 6.8 | The proof separates the list of conclusions from the witnesses for the conditions on the nodes. After identifying the carrier of each rule summand, the equation for the conclusion at its root proves that the constructor is over $F'$. The path records the arity summand even when two rule objects use identical numerical labels. |
| Theorem 6.9 | The pair $(p,z)$ lies in the sentence pullback exactly when $G_{e_A}(p,z)\land\operatorname{Sent}(z)$. Functionality identifies this object with its projection to proof codes $p$. The second projection sends such a proof to its unique sentence conclusion. Its image is the least sentence theory containing the given axioms. |

The unnumbered arguments checked include equality in the syntactic quotient, restriction and range identities, restriction pairing and copairing, the universal program, the comparison with Montagna’s set presentation, and extension to the restriction idempotent completion. The writing review also traced the definitions of the predicate, conclusion index and presenting isomorphism used in Theorem 6.9 to the proof of Lemma 6.8. [Arithmetic and partial maps](arithmetic.md) · [Syntax and derivations](syntax.md) · [Independent proof checks](counter.md) · [Exposition](writing.md)

The question about the scope of the Di Paola–Montagna definition was settled from the original printed p. 646. The authors define the two syntactic systems for every consistent extension of PA. The computable-enumerability assumption in the title concerns their study of these systems. [Di Paola and Montagna, p. 646](https://doi.org/10.2307/2274707)

## Numerical list codes and the Lean correspondence

Let $C(a,w)=2^a(2w+1)$ be the printed code for prepending $a$ to $w$, and $L(a,w)=1+\operatorname{pair}_{\rm F}(a,w)$ be the corresponding operation using Foundation’s arithmetic pairing. Both have empty code $0$. The first few lists distinguish the two operations.

| List | Manuscript code | Lean code |
|---|---:|---:|
| $[\,]$ | 0 | 0 |
| $[0]$ | 1 | 1 |
| $[1]$ | 2 | 3 |
| $[0,0]$ | 3 | 2 |

For the entry predicate $B(x)\equiv x=1$, the printed list predicate holds at $2$, whereas Lean’s list predicate fails at $2$. The recursive conversion from printed codes would have to satisfy $\theta(0)=0$ and $\theta(C(a,w))=L(a,\theta(w))$. Recoding a binary pair while leaving its inputs unchanged does not carry out that recursion. Earlier checks establish finite witness collection and categorical list initiality in Lean’s presentation. No PA proof comparing length and entries for these two encodings on arbitrary internal codes was located. [Foundation constructor](../../../Lean/CategoricalEssentialIncompleteness/V46FiniteSigmaOne.lean#L28-L38) · [Pairing formula](../../../Lean/CategoricalRiceShapiro/ArithmeticCode/NumeralEvaluation.lean#L767-L793) · [Parameterized list construction](../../../Lean/CategoricalEssentialIncompleteness/V46SyntacticListsInitial.lean#L54)

Lean’s derivation constructor satisfies the conclusion equation in its postfix presentation. For Theorem 6.9, the general source constructs the sentence pullback and proves the image calculation. Both projection equations for the isomorphism with the numerical proof-code predicate were located in the arithmetic specialization. The comparison for arbitrary signatures and theories remains open in the correspondence. This reading used static inspection of the Lean sources. [Constructor equation](../../../Lean/CategoricalEssentialIncompleteness/V46SyntacticDerivationTotal.lean#L156-L165) · [General sentence image](../../../Lean/CategoricalEssentialIncompleteness/V46SyntacticSentenceImages.lean#L83-L134) · [Arithmetic projection equations](../../../Lean/CategoricalEssentialIncompleteness/V46NumericalArithmeticSentenceProofCodes.lean#L60-L89) · [Correspondence and outstanding comparisons](../../../FORMALIZATION_STATUS_V111.md#section-6)

Four readers filed independently before the spot check on determinism. Two then read the revised sources. Two clean builds, one from the 27-member source archive, produced the same 115-page PDF. [Frozen input hashes](SHA256SUMS) · [Draw and original report hashes](draw.json) · [Spot check](spot.md) · [Final mathematical reading](final-math.md) · [Final writing reading](final-writing.md) · [Build and galley](galley-applied.json)
