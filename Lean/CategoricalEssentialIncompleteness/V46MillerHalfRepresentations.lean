/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46MillerCutDigits
public import CategoricalEssentialIncompleteness.V46MillerRealComputation

/-! # Two binary representations of one half at a Miller coordinate

An ordinary constant program supplies a coordinate equal to one half.
Replacing only that coordinate's expansion produces names with different
first-digit separators at its program index. -/

@[expose] public section
noncomputable section
open Set Encodable
namespace CategoricalEssentialIncompleteness.V46.Miller.CutDigits

open OracleProgram

def halfIndex : ℕ := encode (ordinaryCode (.const (Rationals.dyadicIndex 1 1)))

theorem halfIndex_eval (p : Bits) (k : ℕ) :
    numberedEval halfIndex p k = Part.some (Rationals.dyadicIndex 1 1) := by
  rw [halfIndex,numberedEval_encode,ordinaryCode_eval,Nat.Partrec.Code.eval_const]

theorem half_coordinate (a : Point) (ha : IsMiller a) : (a halfIndex : ℝ) = 1/2 := by
  let half : Set.Icc (0:ℝ) 1 := ⟨1/2,by norm_num⟩
  have hh := ha halfIndex half (by
    intro p _ k
    refine ⟨Rationals.dyadicIndex 1 1,?_,?_⟩
    · rw [halfIndex_eval]
      exact Part.mem_some _
    · rw [Rationals.q_dyadicIndex_real]
      norm_num [half])
  exact congrArg Subtype.val hh

/-- The two rows are 0.0111... and 0.1000... in binary. -/
def halfRow (upper : Bool) : Bits
  | 0 => if upper then 1 else 0
  | _+1 => if upper then 0 else 1

theorem halfRow_value (upper : Bool) : Real.ofDigits (halfRow upper) = 1/2 := by
  have ones : Real.ofDigits (fun _ : ℕ => (1 : Fin 2)) = 1 :=
    Real.ofDigits_const_last_eq_one 1
  have zeros : Real.ofDigits (fun _ : ℕ => (0 : Fin 2)) = 0 := by
    simp [Real.ofDigits,Real.ofDigitsTerm]
  rw [Real.ofDigits_eq_sum_add_ofDigits _ 1]
  cases upper <;>
    norm_num [halfRow,Real.ofDigitsTerm,ones,zeros]

def replaceRow (p : Bits) (d : ℕ) (b : Bits) : Bits := fun k =>
  if (Nat.unpair k).1 = d then b (Nat.unpair k).2 else p k

theorem replaceRow_represents (p : Bits) (d : ℕ) (b : Bits)
    (hb : Real.ofDigits b = (rho p d : ℝ)) : rho (replaceRow p d b) = rho p := by
  funext n
  apply Subtype.ext
  change Real.ofDigits (fun j => replaceRow p d b (Nat.pair n j)) =
    Real.ofDigits (fun j => p (Nat.pair n j))
  by_cases h : n = d
  · subst n
    simpa [replaceRow,rho] using hb
  · simp [replaceRow,h]

/-- The underlying separators differ on the stated index, with both names
representing the same point and agreeing on every other row. -/
theorem two_separators (a : Point) (ha : IsMiller a) :
    ∃ p q : Bits, p ∈ representations a ∧ q ∈ representations a ∧
      (∀ j, p (Nat.pair halfIndex j) = halfRow false j ∧
        q (Nat.pair halfIndex j) = halfRow true j) ∧
      (∀ n ≠ halfIndex, ∀ j, p (Nat.pair n j) = q (Nat.pair n j)) ∧
      halfIndex ∈ separator p ∧ halfIndex ∉ separator q := by
  obtain ⟨r,hr⟩ := representations_nonempty a
  change rho r = a at hr
  have hrow (q : Bool) : rho (replaceRow r halfIndex (halfRow q)) = a :=
    (replaceRow_represents r halfIndex _ ((halfRow_value q).trans (by rw [hr,half_coordinate a ha]))).trans hr
  refine ⟨replaceRow r halfIndex (halfRow false), replaceRow r halfIndex (halfRow true),
    hrow false, hrow true, ?_, ?_, ?_, ?_⟩
  · intro j
    simp [replaceRow]
  · intro n hn j
    simp [replaceRow,hn]
  · change replaceRow r halfIndex (halfRow false) (Nat.pair halfIndex 0) = 0
    simp [replaceRow,halfRow]
  · change replaceRow r halfIndex (halfRow true) (Nat.pair halfIndex 0) ≠ 0
    simp [replaceRow,halfRow]

end CategoricalEssentialIncompleteness.V46.Miller.CutDigits
