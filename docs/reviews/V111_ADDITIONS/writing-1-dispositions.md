# Replies and final disposition · writing-1

**mathematical-2/C2 → writing-1/F4 — accepted.** The proposed move concerns the recognition and decoding folds, which take the *target* term algebra to be V with variable interpretation the identity. An arbitrary target algebra interpreting variables by a:V→X has term component a. Over B, the chosen term object is V_B=(B×V→B) and the variable algebra and the fold's term component are identities on V_B. Suggested wording before the recognition fold: “Identify the term sort with V by the variable constructor. For recognition and decoding take V as the target term object and its identity as the variable interpretation.” In a slice, pull back these choices. The placement remains optional.

**mathematical-1/C2 → writing-1/F1 and F3 — accepted.** The old version chose a right-packed *presentation of the power* before choosing its premise program. It admits the intended coherent reading, although it did not write the reassociation program. The current text omits that presentation choice. Keep the raw right-packed tree codes, inserting the primitive recursive left-to-right comparison into the choice of premise index. With a predicate P defined by the raw numerical comparisons, (8) can be true of P by construction. The false identification is the next sentence on p. 41, that its right-hand side presents the prescribed summand of H′(P,c). The ternary example distinguishes the two physical encodings; no theorem statement is affected.

For F3, let p:Y→Z be the carrier of a list algebra over the diagram Z. Given a transition a:0→i, the compared component evaluations satisfy
$$
 Y(a)\operatorname{ev}_0=\operatorname{ev}_i\bigl(Z(a)\times (\operatorname{List}X)(a)\bigr)
   :Z_0\times(\operatorname{List}X)_0\longrightarrow Y_i .
$$
Both maps lie over Z(a) after composing with the projection to Z_i. At the empty list this is naturality of nil; on a nonempty list the cons equation and naturality of cons supply the induction step. The comparison from tagged words to the codes of §8.4 is over the same diagram and commutes with entrywise relabeling. This specifies the evaluation target Y and the parameter base Z independently.

**Reciprocal outcomes.** For writing-1/C1–C2, mathematical-2 accepts the version-history qualification and the code-preserving repair. For writing-1/C3, mathematical-1's accumulator and snoc/reverse convention provide the required uniformly defined operation, and the graph map prefixing stacks in the slice over the generic prefix supplies the path operation used there. Mathematical-1 accepts writing-1/C3 and C4; the referee's disposition explicitly records D.2's pair (∅,ℕ) and D.1's pair (∅,∅), separately from joint interpretation and numeral provability.

**Final vote.** Make the local coding correction and keep the statements of the reviewed general results. The locator in Maietti and the computational isomorphism for fork lists clarify the reasons given in the proofs. The pullback and term-fold moves, and the proposed fuller account of the accumulator, remain editorial choices.
