# Third review of Section 5

**Manuscript changed.** This review covered the whole of “Theory extensions and recursion categories,” including Lemma 5.1, Theorems 5.2 and 5.3, and the unnumbered arguments. The section has three numbered results. The eleven items in the preceding review were questions about those results and their applications.

Four readers independently reconstructed the original mathematics or checked its exposition at `a1f77b04c3b9c91e2cc137ad3a72157832b7f6ef`. None found a false numbered result. The revised text supplies calculations previously left to the reader. Theorem 5.3 now states the local point hypotheses already justified by the proof. [Revised Section 5](../../../manuscript/latex/sections/04-theory-extensions.tex) · [Published PDF, p. 26](../../../manuscript/latex/main.pdf#page=26)

## Disposition of the eleven questions

| Passage | Check and disposition |
|---|---|
| §5.1, monic spans | The pullback of the next span's monic leg represents the restriction of its partial inverse composed with the first right leg. The composite span formula follows. The text now specifies which leg is monic at first use. |
| Lemma 5.1, split parameter | For $f(e\times1)=f$, a total index $a$ yields $\tau((ae)\times1)=f$ and $\overline{ae}=e$. The same chosen evaluator therefore works on the split object. Confirmed independently in the spot check. |
| Lemma 5.1, graph and slice evaluator | Added $pm^\dagger=\pi_1mm^\dagger=\pi_1\overline{m^\dagger}$. The evaluator proof now uses totality of $\pi_2$ to identify the restrictions of the candidate and the given family, then checks both components. The graph still supplies the splitting used for the completion. |
| Theorem 5.2, fullness and both adjunctions | Cancelling $i$ determines the common morphism from the middle object of a span to $T$. For a partial morphism with middle object $A$ over $U$, both compositions in each naturality square are computed on $T\times_U A$. The new equations cover arbitrary partial morphisms and identify the second unit as $i_Y^\dagger$. |
| Theorem 5.2, properness and comparison | An isomorphism from $1_U$ to $ip$ would give a right inverse of the monomorphism $i$. The comparison of theorem subobjects uses the inclusion $1_T\times i$ into the pullback of the larger theory. Both arguments stand. |
| Theorem 5.3, constant theories | Wrote rule closure in the subobject order for each arity $n$. Pullback and finite-product preservation transfer the inequalities to the slice. The proof displays both bounds giving $\operatorname{Gen}(Bv)=Bv$. |
| Theorem 5.3, varying theories | For $W$ closed in the slice, put $K=C(W)$ and evaluate along $s_Z=\langle\lambda_U!_Z,1_Z\rangle$. Pulling back the inequality for $K$ along $s_{R_n}$ gives the ground rule inequality, also for $n=0$. The equality $j^*s_\Phi^*K=s_S^*W$ recovers the sentence axioms. Initiality for the ground axioms proves closure. |
| Theorem 5.3, Boolean map | Gave the representing span with separate legs for the inclusion of the theorem and refutation subobjects and the map assigning the two Boolean values. A point of $U$ suffices to reflect both totality and existence of a total extension. |
| §5.2, infinite c.e. subset | The decidable set of first halting stages projects bijectively onto $A$. The inverse enumeration $r$ induces the equivalence of slices. The inclusion $j$ between the same objects misses the identity family when $A$ is proper. The example now follows Theorem 5.2, which proves that last assertion. |
| §5.1, terminal object in the original total category | Isotypicality makes $Q$ terminal if any terminal object exists. Uniqueness of the total index forces $\pi_2=0$; composition with the diagonal gives $1_Q=0_Q$. The argument stands. |
| Theorem 5.3, directions and points | Essential incompleteness of the constant theory implies essential incompleteness of the base theory without a point. The converse and the two Boolean equivalences use a point of $U$. In the final reduction a point of $T$ supplies one in each extension by composition. A common logical theorem remains a sufficient source of points. |

## Independent readings and publication

[Category-theoretic reconstruction](categories.md) · [Closure and incompleteness](theories.md) · [Adversarial reading](adversary.md) · [Mathematical exposition](writing.md) · [Question and filed report hashes](draw.json) · [Independent spot check](spot.md)

Two readers rechecked the revised categorical and logical proofs, including naturality for arbitrary partial maps and rule closure at arity zero. A final writing check led to two terminology corrections and restoration of the subobject/idempotent convention. The final source SHA-256 is `39983502259a56b678f6ae5a86c9793c223a77161ac94496fcff35022e602101`. [Revised categorical proofs](final-categories.md) · [Revised logical proofs](final-theories.md) · [Final writing check](final-writing.md)

Two clean builds, including one from the distributed source ZIP, produced the same 115-page PDF. Section 5 occupies pp. 26–31. Lemma 5.1 begins on p. 27, Theorem 5.2 on p. 28 and Theorem 5.3 on p. 30. [Galley and archive receipt](galley-applied.json)
