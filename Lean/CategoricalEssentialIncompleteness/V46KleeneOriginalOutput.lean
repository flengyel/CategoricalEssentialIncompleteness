/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneBoundedValidity
public import CategoricalEssentialIncompleteness.V46KleeneRawReadoutPA
public import CategoricalEssentialIncompleteness.V46KleeneFixedSectionTotality

/-! # Numerical representation by the two bounded formulas

The unary output function reads Df15 exactly on original unary computations.
Its zero default first matters at an invalid code such as 32. The positive
and negative numeral instances of the computation predicate are PA theorems.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
open scoped Classical
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.OriginalTrace
open KleeneEquational.Arithmetic NumberingRepresentationObstruction
local notation "K" => BoundedRules.firstTest
local notation "U" => BoundedValidity.output
local notation "V" => BoundedValidity.valid

def outputValue (h : ℕ) : ℕ := if (V).val.Evalb ![h] then rawOutput h else 0

theorem output_nat (h y : ℕ) : (U).val.Evalb ![h,y] ↔ y=outputValue h := by
  by_cases hv : (V).val.Evalb ![h]
  · obtain ⟨e,x,hw⟩ := (BoundedValidity.valid_eval h).mp hv
    simpa only [outputValue,ite_eq_left hv] using
      (BoundedValidity.output_at hw y).trans (Arithmetic.output_nat h y)
  · have hn : ¬∃ e x : ℕ, firstAccepted e x h := fun z => hv ((BoundedValidity.valid_eval h).mpr z)
    simpa only [outputValue,ite_eq_right hv] using BoundedValidity.output_invalid hn y

theorem validity_primrec : PrimrecPred (fun h : ℕ => (V).val.Evalb ![h]) := by
  have k := (delta0_primrec Empty.elim (V).sigma_prop).comp
    (Primrec.vector_cons.comp Primrec.id (Primrec.const List.Vector.nil))
  exact k.of_eq fun h => by simp [List.Vector.cons_get,Semiformula.Evalb]

theorem output_primrec : Primrec outputValue :=
  Primrec.ite validity_primrec rawOutput_primrec (Primrec.const 0)

theorem binumerates_K : binumerates K K := by
  intro e x h
  constructor
  · intro yes
    apply sigma_one_completeness (numeralTest K e x h).sigma_prop.of_zero
    simpa [models_iff,numeralTest,numeral_eq_natCast_app,natCast_nat] using yes
  · intro no
    apply sigma_one_completeness (numeralRejection K e x h).sigma_prop.of_zero
    simpa [models_iff,numeralRejection,numeral_eq_natCast_app,natCast_nat] using no

def numeralOutput (h y : ℕ) : 𝚺₀.Sentence := .mkSigma “!(U).val !!h !!y”

theorem output_numeral (h : ℕ) : 𝗣𝗔 ⊢ (numeralOutput h (outputValue h)).val := by
  apply sigma_one_completeness (numeralOutput h (outputValue h)).sigma_prop.of_zero
  simpa [models_iff,numeralOutput,numeral_eq_natCast_app,natCast_nat] using (output_nat h _).mpr rfl

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem invalid_at_thirtyTwo (e x : M) : ¬firstAccepted e x 32 := by
  intro hw
  have he := hw.1.2.2.1
  have root : coordinate 0 (32:M)=5 := (coordinate_zero_eq_root _).trans Arithmetization.root_thirtyTwo
  rw [root] at he
  have hh : coordinate 0 (5:M)=15 := (congrArg (coordinate 0) he).trans (equation_head _ _)
  have limit := BoundedRules.coordinate_bound (0:M) 5
  rw [hh] at limit
  exact (by norm_num : ¬(15:M)≤5) limit

theorem default_at_thirtyTwo (y : M) : (U).val.Evalb ![32,y] ↔ y=0 :=
  BoundedValidity.output_invalid (fun ⟨e,x,hw⟩ => invalid_at_thirtyTwo e x hw) y

end Models

theorem outputValue_thirtyTwo : outputValue 32=0 :=
  ((output_nat 32 0).mp ((default_at_thirtyTwo 0).mpr rfl)).symm

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.OriginalTrace
