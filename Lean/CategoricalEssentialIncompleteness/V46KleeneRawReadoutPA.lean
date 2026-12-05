/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneEquationalDefault
public import CategoricalEssentialIncompleteness.V46KleeneEquationalEvaluation

/-! # A PA proof for an unsuccessful raw deduction number

Df15 takes the value one at 32. Df13 rejects 32 at every program and input.
Its putative conclusion has code five, while every equation number has the
factor two to the fifteenth power.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.Arithmetization

open Rules
open KleeneEquational.Arithmetic

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (U := 𝗣𝗔) inferInstance

theorem power_castExponent (b : M) (n : ℕ) : power b (n:M)=b^n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

theorem root_thirtyTwo : root (32:M) = 5 := by
  symm
  apply (root_iff _ _).mp
  apply (exponentGraph_eval _ _ _).mpr
  right
  have hp : power (2:M) 5 = 32 := by
    calc
      power (2:M) 5 = 2^(5:ℕ) := power_castExponent (2:M) 5
      _ = 32 := by norm_num
  have hnd : ¬(2:M) ∣ 1 := (natPrime_cast 2 (by decide) (M := M)).not_dvd_one
  exact ⟨by norm_num,1,by simp [hp],hnd⟩

theorem thirtyTwo_unsuccessful (e x : M) : ¬successful.val.Evalb ![e,x,32] := by
  intro h
  have hh := ((successful_eval _ _ _).mp h).2.1
  rw [root_thirtyTwo] at hh
  let b := power 3 (power 2 (principalValue e) * power 3 (numeralValue x))
  let d := power 5 (right (5:M))
  have hb : 1≤b := FFL.FirstOrder.Arithmetic.pos_iff_one_le.mp (power_pos 3 _ (by norm_num))
  have hd : 1≤d := FFL.FirstOrder.Arithmetic.pos_iff_one_le.mp (power_pos 5 _ (by norm_num))
  have hsmall : (5:M)<power 2 15 := (by norm_num : (5:M)<15).trans (lt_power 2 15 (by norm_num))
  have heq : (5:M) = power 2 15 * b * d := hh
  exact (ne_of_lt ((hsmall.trans_le (le_mul_of_one_le_right (by positivity) hb)).trans_le
    (le_mul_of_one_le_right (by positivity) hd))) heq

end Models

def readoutAtThirtyTwo : 𝚺₁.Sentence := .mkSigma “!output.val 32 1”

theorem readoutAtThirtyTwo_PA : 𝗣𝗔 ⊢ readoutAtThirtyTwo.val := by
  apply sigma_one_completeness readoutAtThirtyTwo.sigma_prop
  have h := (output_nat 32 1).mpr rawOutput_thirtyTwo.symm
  simpa [models_iff,readoutAtThirtyTwo,numeral_eq_natCast_app] using h

def invalidReadout : ArithmeticSentence :=
  “!output.val 32 1 ∧ ∀ e x, ¬!successful.val e x 32”

theorem invalidReadout_PA : 𝗣𝗔 ⊢ invalidReadout := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have hv : M↓[ℒₒᵣ] ⊧ readoutAtThirtyTwo.val := models_of_provable inferInstance readoutAtThirtyTwo_PA
  simpa [models_iff,invalidReadout,readoutAtThirtyTwo,numeral_eq_natCast_app,thirtyTwo_unsuccessful] using hv

end CategoricalEssentialIncompleteness.V46.KleeneEquational.Arithmetization
