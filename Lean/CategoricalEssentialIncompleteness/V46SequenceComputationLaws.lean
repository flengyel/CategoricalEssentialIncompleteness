/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46SequenceComputationNumbering
public import CategoricalEssentialIncompleteness.V46CertificateEvaluation
public import CategoricalEssentialIncompleteness.V46CertificateRecursion

/-! # Output, parameter and recursion equations for recorded computations

The sequence reader and the least-computation graph use the bounded tests of
`SequenceComputationNumbering`. Equality with the history-evaluation graph
at each internal program index gives the indices for Lemma 6.1 and the PA
recursion theorem for this presentation.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch

namespace CategoricalEssentialIncompleteness.V46.SequenceComputationNumbering
open EvaluatorComputationSequences CertificateParameters

def sequenceGraph : 𝚺₀.Semisentence 2 := .mkSigma
  “q v. ∃ d < q + 1, !pi₁Def.val d q ∧ ∃ r < d + 1, !pi₂Def.val r d ∧ !pi₁Def.val v r”

def lastOutputSentence : ArithmeticSentence := let W := sequenceGraph
  “∀ q y, !output.val q y ↔ (!valid.val q ∧ ∃ v l i, !W.val q v ∧ !lenDef.val l v ∧
    !subDef.val i l 1 ∧ !nthDef.val y v i) ∨ (¬!valid.val q ∧ y = 0)”

theorem last_output_PA : 𝗣𝗔 ⊢ lastOutputSentence := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have hs (q v : M) : sequenceGraph.val.Evalb ![q,v] ↔ v = sequence q := by
    simp [sequenceGraph, sequence, Arithmetic.lt_succ_iff_le, pi₁_le_self, pi₂_le_self]
  have hu (q y : M) : output.val.Evalb ![q,y] ↔ y = readOutput q := output_eval q y
  simp [models_iff, lastOutputSentence, hs, hu, sub_defined.iff]
  intro q y
  classical
  by_cases hq : valid.val.Evalb ![q] <;> simp [readOutput, lastItem, hq]

def evaluationLaws : ArithmeticSentence := let E := ExponentialPairing.graph
  let S := specializationGraph
  let C := CertificateNumbering.compositionGraph
  “(∀ e x y z, !graph.val e x y → !graph.val e x z → y = z) ∧
    (∀ e x p y, !E.val p e x → (!graph.val !!UniformTrace.universalIndex p y ↔ !graph.val e x y)) ∧
    (∀ e a, ∃ j, !S.val j e a) ∧
    (∀ e a j p x y, !S.val j e a → !E.val p a x → (!graph.val j x y ↔ !graph.val e p y)) ∧
    (∀ f e, ∃ j, !C.val j f e) ∧
    ∀ f e j x z, !C.val j f e → (!graph.val j x z ↔ ∃ y, !graph.val e x y ∧ !graph.val f y z)”

theorem evaluation_PA : 𝗣𝗔 ⊢ evaluationLaws := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have h := consequence_iff.mp (Theory.Proof.sound CertificateNumbering.evaluation_PA) M inferInstance
  simpa [models_iff, evaluationLaws, CertificateNumbering.evaluationLaws, graph_eval,
    CertificateNumbering.least_graph, -KleeneComputation.graph_eval] using h

def sectionLaws (e : ℕ) : ArithmeticSentence := let S := specializationGraph
  let i := CertificateNumbering.sectionIndex e
  “(∀ a p, !graph.val !!i a p ↔ !S.val p !!e a) ∧
    ∀ a, ∃ p, !graph.val !!i a p ∧ ∀ r, !graph.val !!i a r → r = p”

theorem section_PA (e : ℕ) : 𝗣𝗔 ⊢ sectionLaws e := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have h := consequence_iff.mp (Theory.Proof.sound (CertificateNumbering.section_PA e)) M inferInstance
  simpa [models_iff, sectionLaws, CertificateNumbering.sectionLaws, graph_eval,
    CertificateNumbering.least_graph, -KleeneComputation.graph_eval] using h

theorem recursion_PA (B : 𝚺₁.Semisentence 3) (hb : 𝗣𝗔 ⊢ KleeneComputation.functionalFamilySentence B) :
    ∃ i : ℕ, 𝗣𝗔 ⊢ KleeneComputation.recursionSentence graph B i := by
  obtain ⟨i, hi⟩ := CertificateNumbering.recursion_PA B hb
  refine ⟨i, ?_⟩
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have h := consequence_iff.mp (Theory.Proof.sound hi) M inferInstance
  simpa [models_iff, KleeneComputation.recursionSentence, graph_eval,
    CertificateNumbering.least_graph, -KleeneComputation.graph_eval] using h

theorem traceCode_PA : 𝗣𝗔 ⊢ KleeneComputation.traceCodeGraphSentence computation outputGraph nativePair :=
  KleeneComputation.traceCodeGraph_PA computation outputGraph nativePair nativePair_PA

end CategoricalEssentialIncompleteness.V46.SequenceComputationNumbering
