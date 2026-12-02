/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneNumberingComparison
public import CategoricalEssentialIncompleteness.V46FiniteSigmaOne
public import FailureOfComposition.RangeGodel

/-! # Numeralwise representation and uniform interpretation of a numbering

A bounded test may check that its input does not bound any proof of a contradiction
in PA. This preserves every standard computation of the original test. A uniform
interpreter for the modified test would make PA prove its own consistency.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch FailureOfComposition.ConcreteIndices
open FailureOfComposition.ConcreteEmptyGraph
open CategoricalRiceShapiro.PartialRecursive
namespace CategoricalEssentialIncompleteness.V46.NumberingRepresentationObstruction

def restrictedTest (K : 𝚺₀.Semisentence 3) : 𝚺₀.Semisentence 3 :=
  let B := FiniteSigmaOne.witnessMatrix (proofBotPredicate 𝗣𝗔)
  .mkSigma “e x q. !K.val e x q ∧ ∀ p < x+1, ∀ w < x+1, ¬!B.val w p”

variable (K : 𝚺₀.Semisentence 3) (U : Graph)

theorem restrictedTest_eval {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (e x q : M) :
    (restrictedTest K).val.Evalb ![e,x,q] ↔ K.val.Evalb ![e,x,q] ∧
      ∀ p ≤ x, ∀ w ≤ x, ¬(FiniteSigmaOne.witnessMatrix (proofBotPredicate 𝗣𝗔)).val.Evalb ![w,p] := by
  simp [restrictedTest,Arithmetic.lt_succ_iff_le]

theorem standard_test (e x q : ℕ) :
    (restrictedTest K).val.Evalb ![e,x,q] ↔ K.val.Evalb ![e,x,q] := by
  rw [restrictedTest_eval]
  refine ⟨And.left,fun hk => ⟨hk,?_⟩⟩
  intro p _ w _ hw
  have hp := (FiniteSigmaOne.witnessMatrix_eval (proofBotPredicate 𝗣𝗔) p).mpr ⟨w,hw⟩
  have hn := consequence_iff.mp (Theory.Proof.sound (proofBotPredicate_numeral_refutation 𝗣𝗔 p)) ℕ inferInstance
  have hneg : ¬ (proofBotPredicate 𝗣𝗔).val.Evalb ![p] := by
    simpa [models_iff,Semiformula.eval_substs,numeral_eq_natCast_app,natCast_nat] using hn
  exact hneg hp

def numeralComparison (e x q : ℕ) : 𝚺₀.Semisentence 0 :=
  let L := restrictedTest K
  .mkSigma “!L.val !!(e) !!(x) !!(q) ↔ !K.val !!(e) !!(x) !!(q)”

theorem numeral_test_PA (e x q : ℕ) : 𝗣𝗔 ⊢ (numeralComparison K e x q).val := by
  apply sigma_one_completeness (numeralComparison K e x q).sigma_prop.of_zero
  simpa [models_iff,numeralComparison,numeral_eq_natCast_app,natCast_nat] using standard_test K e x q

theorem standard_graph (e x y : ℕ) :
    (KleeneComputation.graph (restrictedTest K) U).val.Evalb ![e,x,y] ↔
      (KleeneComputation.graph K U).val.Evalb ![e,x,y] := by
  simp [KleeneComputation.graph,KleeneComputation.least,standard_test]

theorem standard_trace (e x h y : ℕ) :
    (KleeneComputation.trace (restrictedTest K) U).val.Evalb ![e,x,h,y] ↔
      (KleeneComputation.trace K U).val.Evalb ![e,x,h,y] := by
  simp [KleeneComputation.trace_eval,KleeneComputation.least,standard_test]

/-- Coverage only asserts that some program produces some output on each input. -/
def coverage (G : 𝚺₁.Semisentence 3) : ArithmeticSentence := “∀ x, ∃ e y, !G.val e x y”

theorem coverage_unprovable : 𝗣𝗔 ⊬ coverage (KleeneComputation.graph (restrictedTest K) U) := by
  intro h
  apply proofBotPredicate_absence_unprovable 𝗣𝗔
  apply complete.{0} 𝗣𝗔
  intro M _ hM
  have hcover := consequence_iff.mp (Theory.Proof.sound h) M hM
  have hcover' : ∀ x : M, ∃ e y : M, (KleeneComputation.graph (restrictedTest K) U).val.Evalb ![e,x,y] := by
    simpa [models_iff,coverage] using hcover
  have hempty (p : M) : ¬ (proofBotPredicate 𝗣𝗔).val.Evalb ![p] := by
    intro hp
    obtain ⟨w,hw⟩ := (FiniteSigmaOne.witnessMatrix_eval (proofBotPredicate 𝗣𝗔) p).mp hp
    obtain ⟨e,y,hg⟩ := hcover' ⟪p,w⟫
    obtain ⟨q,hq⟩ := (KleeneComputation.graph_eval _ _ _ _ _).mp hg
    have hleast := ((KleeneComputation.trace_eval _ _ _ _ _ _).mp hq).1
    have hr := ((KleeneComputation.least_eval _ _ _ _).mp hleast).1
    exact ((restrictedTest_eval K _ _ _).mp hr).2 p (le_pair_left p w) w (le_pair_right p w) hw
  simpa [models_iff,absenceSentence] using hempty

theorem exists_uncovered_input :
    ∃ (M : Type) (s : ORingStructure M), letI := s;
      M↓[ℒₒᵣ] ⊧* 𝗣𝗔 ∧ ∃ x : M, ∀ e y : M,
        ¬(KleeneComputation.graph (restrictedTest K) U).val.Evalb ![e,x,y] := by
  by_contra hn
  apply coverage_unprovable K U
  apply complete.{0} 𝗣𝗔
  intro M s hM
  have hc (x : M) : ∃ e y : M, (KleeneComputation.graph (restrictedTest K) U).val.Evalb ![e,x,y] := by
    by_contra hx
    exact hn ⟨M,s,hM,x,fun e y h => hx ⟨e,y,h⟩⟩
  simpa [models_iff,coverage] using hc

theorem reverse_unprovable (S : 𝚺₁.Semisentence 3) (v : ℕ) :
    𝗣𝗔 ⊬ KleeneComputation.reverseSentence (KleeneComputation.graph (restrictedTest K) U) S v := by
  intro h
  apply coverage_unprovable K U
  apply complete.{0} 𝗣𝗔
  intro M _ hM
  let G := KleeneComputation.graph (restrictedTest K) U
  have hu := consequence_iff.mp (Theory.Proof.sound h) M hM
  have hu' : ∀ i : M, (∃ j : M, S.val.Evalb ![j,(v : M),i]) ∧
      ∀ j x y : M, S.val.Evalb ![j,(v : M),i] →
        (G.val.Evalb ![j,x,y] ↔ UniformTrace.graph.val.Evalb ![i,x,y]) := by
    simpa [models_iff,KleeneComputation.reverseSentence,numeral_eq_natCast_app,G] using hu
  have hc (x : M) : ∃ j y : M, G.val.Evalb ![j,x,y] := by
    let i : M := (Kleene.identityIndex : ℕ)
    obtain ⟨j,hj⟩ := (hu' i).1
    refine ⟨j,x,((hu' i).2 j x x hj).mpr ?_⟩
    exact (UniformTrace.standard_graph_stages_iff Kleene.identityIndex x x).mpr
      ⟨x+1,UniformTrace.identity_stage (x+1) x (by simp)⟩
  simpa [models_iff,coverage,G] using hc

end CategoricalEssentialIncompleteness.V46.NumberingRepresentationObstruction
