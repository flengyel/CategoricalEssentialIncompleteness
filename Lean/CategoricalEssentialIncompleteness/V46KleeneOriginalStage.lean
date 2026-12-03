/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneBoundedRulesComputation
public import CategoricalEssentialIncompleteness.V46KleeneChosenTraceSentences

/-! # Computation stages for Kleene's least accepted deduction

Let a bounded output formula agree with the equational output relation
on least accepted deductions in a model of PA. Then the two definitions
give the same stage values, trace codes, and program input-output
relation in that model.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.OriginalStage
open KleeneEquational.Arithmetic
local notation "K" => BoundedRules.firstTest
local notation "P" => CertificateParameters.nativePair

abbrev reader (U : 𝚺₀.Semisentence 2) : Graph := .mkSigma U.val U.sigma_prop.of_zero

def family (U : 𝚺₀.Semisentence 2) : 𝚺₁.Semisentence 3 :=
  ChosenTrace.byTrace (KleeneComputation.traceCode K (reader U) P)

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def reads (U : 𝚺₀.Semisentence 2) (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] : Prop :=
  ∀ e x q y : M, firstAccepted e x q → (U.val.Evalb ![q,y] ↔ rawOutputGraph.val.Evalb ![q,y])

theorem least_at (e x q : M) : (KleeneComputation.least K).val.Evalb ![e,x,q] ↔ firstAccepted e x q := by
  simp only [KleeneComputation.least_eval,BoundedRules.first_eval]
  exact ⟨And.left,fun h => ⟨h,fun r hr hh => hr.ne (firstAccepted_unique hh h)⟩⟩

theorem stage_at (U : 𝚺₀.Semisentence 2) (hU : reads U M) (e x h o : M) :
    (KleeneComputation.stage K (reader U)).val.Evalb ![e,x,h,o] ↔ stageGraph.val.Evalb ![e,x,h,o] := by
  rcases FFL.FirstOrder.Arithmetic.zero_or_succ o with rfl | ⟨y,rfl⟩
  · rw [KleeneComputation.stage_zero]
    simp [stageGraph_eval,BoundedRules.first_eval]
  · rw [KleeneComputation.stage_succ]
    have s : stageGraph.val.Evalb ![e,x,h,y+1] ↔
        ∃ q≤h, firstAccepted e x q ∧ rawOutputGraph.val.Evalb ![q,y] := by simp [stageGraph_eval]
    rw [s]
    refine exists_congr fun q => and_congr_right fun _ => ?_
    rw [least_at]
    exact and_congr_right fun hk => hU e x q y hk

theorem trace_at (U : 𝚺₀.Semisentence 2) (hU : reads U M) (e x h y : M) :
    (KleeneComputation.trace K (reader U)).val.Evalb ![e,x,h,y] ↔ firstStage.val.Evalb ![e,x,h,y] := by
  rw [KleeneComputation.trace_eval,firstStage_eval,least_at]
  exact and_congr_right fun hk => hU e x h y hk

theorem pair_at (U : 𝚺₀.Semisentence 2) (hU : reads U M) (e x t : M) :
    (KleeneComputation.traceCode K (reader U) P).val.Evalb ![e,x,t] ↔ deductionTrace.val.Evalb ![e,x,t] := by
  rw [KleeneComputation.traceCode_eval,deductionTrace,pairedTrace_eval]
  exact exists_congr fun h => exists_congr fun y => and_congr_right fun _ => trace_at U hU e x h y

theorem family_at (U : 𝚺₀.Semisentence 2) (hU : reads U M) (e x y : M) :
    (family U).val.Evalb ![e,x,y] ↔ computationGraph.val.Evalb ![e,x,y] := by
  calc
    (family U).val.Evalb ![e,x,y] ↔ ChosenTrace.ordinary.val.Evalb ![e,x,y] := by
      simp [family,ChosenTrace.ordinary,ChosenTrace.byTrace,pair_at U hU]
    _ ↔ _ := ChosenTrace.ordinary_at e x y

theorem passing_code (U : 𝚺₀.Semisentence 2) (hU : reads U M) (e x y : M) :
    (family U).val.Evalb ![e,x,y] ↔ ∃ q : M, (K).val.Evalb ![e,x,q] ∧ U.val.Evalb ![q,y] := by
  rw [family_at U hU,computationGraph_eval]
  refine exists_congr fun q => ?_
  rw [BoundedRules.first_eval]
  exact and_congr_right fun hk => (hU e x q y hk).symm

end Models

theorem computation_primrec : PrimrecPred (fun p : ℕ × ℕ × ℕ => (K).val.Evalb ![p.1,p.2.1,p.2.2]) :=
  leastDeduction_primrec.of_eq (fun p => (BoundedRules.first_nat p.1 p.2.1 p.2.2).symm)

theorem stage_nat (U : 𝚺₀.Semisentence 2) (hU : reads U ℕ) (e x h o : ℕ) :
    (KleeneComputation.stage K (reader U)).val.Evalb ![e,x,h,o] ↔ o=FirstStage.numericalStage (e,x,h) :=
  (stage_at U hU e x h o).trans (stageGraph_nat e x h o)

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.OriginalStage
