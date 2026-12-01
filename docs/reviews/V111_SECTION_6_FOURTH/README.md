# Section 6, fourth reading

All nine numbered results hold. Two passages on the [reviewed revision](https://github.com/flengyel/CategoricalEssentialIncompleteness/tree/4927bcd26a0b4dfc5f01eb755056c8076729a177) admit a stronger reading than their proofs establish.

* In the predicate category, composing the graph $\Gamma:C\to D$ with the identity on $C$ gives $C(x)\land\Gamma(x,y)$. The other composite gives $\Gamma(x,y)\land D(y)$. Their equality to $\Gamma$ uses its support in $T$. Associativity follows by reassociating existential quantifiers. [Predicate categories and evaluation](foundations.md) · [Test of the pure-logic reading](cross.md)
* The least sentence theory in Theorem 6.9 is represented by the inclusion $(\omega,t_A)\hookrightarrow S$ in $\operatorname{Tot}(\operatorname{Split}(S_T))$. An idempotent of $S_T$ need not split in $S_T$. For example, take the variable and symbol objects to be empty. There are then no terms or formulas and $t_A=0$. A splitting $mr=0$, $rm=1_X$ would give $1_X=r(mr)m=0$. Every object of $S_T$ is isomorphic to $\omega$, whose identity differs from zero for consistent $T$. [Writing findings](writing.md) · [Correction to an equation number in the initial filing](writing-correction.md)

## Proofs and notation

| Result | Inference checked |
|---|---|
| Lemma 6.1 | The successful Kleene computation code and the pair recording the least stage and output have distinct roles. The program pairing supplies the parameter theorem. The object pairing determines the input to the universal morphism. |
| Lemma 6.2 | Least-witness search realizes the existential domain even for a multivalued relation. Identifying the selected graph with the whole relation requires its provable functionality. |
| Lemma 6.3 | The image predicate is existential projection of the graph. Reversing the search gives a section of a provable surjection. The kernel-pair projections of a monomorphism prove the injectivity needed for its partial inverse. |
| Lemma 6.4 | A single sequence records a witness at each input position. Induction in PA extends the witness sequence one position at a time and includes the empty case. |
| Proposition 6.5 | A successful scan preserves the lower stack. If a prefix leaves $\sigma$ from the empty stack, it leaves $\rho\sigma$ from $\rho$. The words in the new entries concatenate to the prefix. These facts recover the ordered arguments at the final constructor, including for nullary symbols. Membership of labels is checked on the parsed word. |
| Proposition 6.6 | The evaluation graph over a parameter requires both $P(p)$ and $\operatorname{List}_B(w)$. The nil and cons operations are total in the fiber over $p$. Induction in $T$ gives the unique evaluation of the list in this fiber. |
| Proposition 6.7 | A binder for $x$ removes all free occurrences of $x$ from the quantified formula. A different binder $y$ adds a capture obstruction precisely when $x$ occurs free in its body and $y$ occurs free in the replacement. The constructor equations identify this occurrence test with the success tag on the supported source. |
| Lemma 6.8 | Its statement allows any extension of PA. The predicate equivalence and list constructions used in the proof need only this inclusion of theories. The constructor, root conclusion and both tree–path inverses respect the ordered premises. |
| Theorem 6.9 | The image of the sentence-conclusion morphism is the inverse image of the formula theory under the sentence inclusion. The partial identity $t_A$ represents the inclusion of that image in the split total category. |

The unnumbered checks included composition in the quotient, the comparison with the set presentation, the restriction and range identities, pairing and copairing, the Turing parameter, zeros, and partial maps after splitting. The independent spot check recovers the common graph of two morphisms restricted to a range. The witness used in the range predicate is local to the proof and requires no choice. [Draw and initial report hashes](draw.json) · [Range agreement](spot.md) · [Syntax, lists and derivations](induction.md)

## Substitution check and build

A second substitution procedure enumerated the free occurrences of the variable, inspected their enclosing binders, and replaced those occurrences at their positions in the word. It agreed with the manuscript’s recursion on 277,536 supported formula triples and 2,352 term substitutions. In 1,656 cases an enclosing quantifier bound the variable being replaced and returned the original formula even though substitution in its body had failed. The report specifies the signature and size bounds. The proof for arbitrary codes uses induction in PA. [Finite comparison](examples.md) · [Reproducible calculation](examples.py)

The frozen inputs and five independent filings precede the draw. Two readers then checked the revised sources. Clean builds from the working sources and the 27-member archive produced the same 115-page PDF. Section 6 occupies pp. 31–45. The formalization record distinguishes the Lean evaluator and proof-word representations from the printed ones. This reading included source comparisons and manuscript builds only. [Frozen inputs](SHA256SUMS) · [Reciprocal response](writing-challenges.md) · [Final mathematical reading](final-math.md) · [Final writing reading](final-writing.md) · [Build and galley](galley-applied.json) · [Formalization correspondence](../../../FORMALIZATION_STATUS_V111.md#section-6) · [Manuscript](../../../manuscript/latex/main.pdf)
