/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneBoundedValiditySystems
public import CategoricalEssentialIncompleteness.V46KleeneBoundedRulesComputation

/-! # Bounded validity and the zero-default reader at the original computation number

A valid unary computation number is the least principal deduction of some
system at some input. The bounded test quantifies over a set of small
equations, the principal letter, and the input. The output reads the original
right numeral on valid computations and gives zero elsewhere.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped Classical
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedValidity
open KleeneEquational.Arithmetic

def permitted : 𝚺₀.Semisentence 2 := fromSet BoundedRules.unaryTest BoundedRules.binaryTest

def selectedFormula (D : 𝚺₀.Semisentence 2) (H : 𝚺₀.Semisentence 3) : 𝚺₀.Semisentence 4 := .mkSigma
  “A p x w. (!D.val w A ∧ !H.val p x w) ∧ ∀ n<w, ¬(!D.val n A ∧ !H.val p x n)”

def selected : 𝚺₀.Semisentence 4 := selectedFormula permitted BoundedRules.headTest

def validityFormula (S : 𝚺₀.Semisentence 4) : 𝚺₀.Semisentence 1 := .mkSigma
  “h. ∃ A<2*(h+1), ∃ p<h+1, ∃ x<h+1, !S.val A p x h”

def valid : 𝚺₀.Semisentence 1 := validityFormula selected

def outputFormula (V : 𝚺₀.Semisentence 1) (N : 𝚺₀.Semisentence 2) : 𝚺₀.Semisentence 2 := .mkSigma
  “h y. (!V.val h ∧ !N.val h y) ∨ (¬!V.val h ∧ y=0)”

def output : 𝚺₀.Semisentence 2 := outputFormula valid BoundedRules.outputNumeral

def validityLaw (V : 𝚺₀.Semisentence 1) (U : 𝚺₀.Semisentence 2)
    (K : 𝚺₀.Semisentence 3) (O : 𝚺₁.Semisentence 2) : ArithmeticSentence :=
  “(∀ h, !V.val h ↔ ∃ e x, !K.val e x h) ∧
    (∀ h y, !V.val h → (!U.val h y ↔ !O.val h y)) ∧
    (∀ h y, ¬!V.val h → (!U.val h y ↔ y=0)) ∧
    ∀ h, ∃ y, !U.val h y ∧ ∀ z, !U.val h z → z=y”

def validityLaws : ArithmeticSentence := validityLaw valid output BoundedRules.firstTest rawOutputGraph

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance boundedValiditySigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 :=
  models_of_subtheory (U := 𝗣𝗔) inferInstance

theorem permitted_at {z A h w : M} (ha : agrees z A h) (hw : w≤h) :
    permitted.val.Evalb ![w,A] ↔ derives z w :=
  fromSet_at _ _ BoundedRules.unaryTest_eval BoundedRules.binaryTest_eval ha hw

private theorem selected_eval (A p x w : M) : selected.val.Evalb ![A,p,x,w] ↔
    (permitted.val.Evalb ![w,A] ∧ BoundedRules.withHead p x w) ∧
    ∀ n<w, ¬(permitted.val.Evalb ![n,A] ∧ BoundedRules.withHead p x n) := by
  have he (p q : Prop) : (¬p ∨ ¬q) ↔ (p → ¬q) := by
    classical
    tauto
  simp [selected,selectedFormula,BoundedRules.head_eval,he]

theorem selected_at {z A h p x w : M} (ha : agrees z A h) (hq : principalFunction z=p) (hw : w≤h) :
    selected.val.Evalb ![A,p,x,w] ↔ firstAccepted z x w := by
  have atStage (n : M) (hn : n≤h) :
      (permitted.val.Evalb ![n,A] ∧ BoundedRules.withHead p x n) ↔ accepted z x n := by
    rw [permitted_at ha hn]
    simp only [accepted,principalConclusion,BoundedRules.withHead,hq]
  rw [selected_eval,firstAccepted,atStage w hw]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro n
  apply forall_congr'
  intro hn
  rw [atStage n (hn.le.trans hw)]

private theorem validity_witness (h : M) : valid.val.Evalb ![h] ↔
    ∃ A<2*(h+1), ∃ p≤h, ∃ x≤h, selected.val.Evalb ![A,p,x,h] := by
  simp [valid,validityFormula,FFL.FirstOrder.Arithmetic.lt_succ_iff_le]

theorem valid_eval (h : M) : valid.val.Evalb ![h] ↔ ∃ z x : M, firstAccepted z x h := by
  rw [validity_witness]
  constructor
  · rintro ⟨A,_,p,_,x,_,hw⟩
    have hp := ((selected_eval A p x h).mp hw).1.2.1
    obtain ⟨z,_,head,rows⟩ := system_for A p h hp
    exact ⟨z,x,(selected_at rows head le_rfl).mp hw⟩
  · rintro ⟨z,x,hw⟩
    obtain ⟨A,small,rows⟩ := slice z h
    have bounds := BoundedRules.head_bounds (show BoundedRules.withHead (principalFunction z) x h from hw.1.2)
    exact ⟨A,small,principalFunction z,bounds.1,x,bounds.2,(selected_at rows rfl le_rfl).mpr hw⟩

theorem output_eval (h y : M) : output.val.Evalb ![h,y] ↔
    ((∃ z x : M, firstAccepted z x h) ∧ rawOutputGraph.val.Evalb ![h,y]) ∨
    ((¬∃ z x : M, firstAccepted z x h) ∧ y=0) := by
  by_cases here : ∃ z x : M, firstAccepted z x h
  · obtain ⟨z,x,hw⟩ := here
    have v := (valid_eval h).mpr ⟨z,x,hw⟩
    have someStage : ∃ z x : M, firstAccepted z x h := ⟨z,x,hw⟩
    simp [output,outputFormula,v,someStage,BoundedRules.outputNumeral_eval,
      principalConclusion_output hw.1.2 y]
  · simp [output,outputFormula,valid_eval,here]

theorem output_at {z x h : M} (hw : firstAccepted z x h) (y : M) :
    output.val.Evalb ![h,y] ↔ rawOutputGraph.val.Evalb ![h,y] := by
  have found : ∃ q t : M, firstAccepted q t h := ⟨z,x,hw⟩
  simp [output_eval,found]

theorem output_invalid {h : M} (invalid : ¬∃ z x : M, firstAccepted z x h) (y : M) :
    output.val.Evalb ![h,y] ↔ y=0 := by simp [output_eval,invalid]

theorem output_unique (h : M) : ∃! y : M, output.val.Evalb ![h,y] := by
  by_cases here : ∃ z x : M, firstAccepted z x h
  · obtain ⟨z,x,hw⟩ := here
    simpa only [output_at hw] using output_existsUnique h
  · exact ⟨0,(output_invalid here 0).mpr rfl,fun y hy => (output_invalid here y).mp hy⟩

private theorem laws_model : M↓[ℒₒᵣ] ⊧ validityLaws := by
  have projection (h : M) : valid.val.Evalb ![h] ↔ ∃ e x : M, BoundedRules.firstTest.val.Evalb ![e,x,h] := by
    simpa only [BoundedRules.first_eval] using valid_eval h
  have positive (h y : M) (hv : valid.val.Evalb ![h]) :
      output.val.Evalb ![h,y] ↔ rawOutputGraph.val.Evalb ![h,y] := by
    obtain ⟨_,_,first⟩ := (valid_eval h).mp hv
    exact output_at first y
  have negative (h y : M) (hv : ¬valid.val.Evalb ![h]) :
      output.val.Evalb ![h,y] ↔ y=0 := output_invalid (fun hfound => hv ((valid_eval h).mpr hfound)) y
  have total (h : M) : ∃ y : M, output.val.Evalb ![h,y] ∧ ∀ z : M, output.val.Evalb ![h,z] → z=y :=
    output_unique h
  simpa [models_iff,validityLaws,validityLaw] using
    And.intro projection (And.intro positive (And.intro negative total))

end Models

theorem validity_PA : 𝗣𝗔 ⊢ validityLaws := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  exact laws_model

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedValidity
