/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46SyntaxLabelRecords

/-! # Polynomial records for the constructor tags of Proposition 6.5

The internal polynomial uses nested binary sums for the constructors. At a
record the child positions have value zero. The following encoding puts the
original symbol in its coefficient position and exhibits the inverse on
both records of a matched constructor.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FailureOfComposition.CodedObjectMembership
namespace CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords
namespace Constructor
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def arityInput : (d : ℕ) → Fin (d + 1) → M → M
  | 0, _, x => x
  | n + 1, k, x => Fin.lastCases ⟪x,1⟫ (fun j => ⟪arityInput n j x,0⟫) k

theorem arityInput_injective (d : ℕ) (i j : Fin (d + 1)) (x y : M) :
    arityInput d i x = arityInput d j y ↔ i = j ∧ x = y := by
  constructor
  · induction d with
    | zero =>
      intro h
      exact ⟨(Fin.eq_zero i).trans (Fin.eq_zero j).symm,h⟩
    | succ n ih =>
      revert j
      refine Fin.lastCases ?_ (fun k => ?_) i
      · intro j
        refine Fin.lastCases ?_ (fun j => ?_) j
        · intro h
          simpa [arityInput,pair_eq_pair_iff] using h
        · intro h
          simp [arityInput] at h
      · intro j
        refine Fin.lastCases ?_ (fun j => ?_) j
        · intro h
          simp [arityInput] at h
        · intro h
          have h' : arityInput n k x = arityInput n j y := by
            simpa [arityInput,pair_eq_pair_iff] using h
          obtain ⟨rfl,rfl⟩ := ih k j h'
          exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    rfl

variable {d : ℕ}

/-- The last record of the native polynomial word, including its outer sort tag. -/
def polynomialRecord : Constructor d → M → M
  | .variableName, x => ⟪⟪x,0⟫,0⟫
  | .functionSymbol k, f => ⟪⟪arityInput d k ⟪f,0⟫,1⟫,0⟫
  | .equality, _ => ⟪⟪⟪⟪⟪⟪0,0⟫,0⟫,0⟫,0⟫,0⟫,1⟫
  | .relationSymbol k, r => ⟪⟪⟪⟪⟪arityInput d k ⟪r,0⟫,1⟫,0⟫,0⟫,0⟫,1⟫
  | .negation, _ => ⟪⟪⟪⟪0,1⟫,0⟫,0⟫,1⟫
  | .implication, _ => ⟪⟪⟪⟪0,0⟫,1⟫,0⟫,1⟫
  | .quantifier, x => ⟪⟪⟪x,0⟫,1⟫,1⟫

theorem polynomialRecord_eq_iff (c e : Constructor d) (l m : M) :
    c.polynomialRecord l = e.polynomialRecord m ↔ c = e ∧ (c.labelled = true → l = m) := by
  cases c <;> cases e <;>
    simp [polynomialRecord,labelled,arityInput_injective]

theorem same_record_iff (c e : Constructor d) (l m : M) :
    c.record l = e.record m ↔ c.polynomialRecord l = e.polynomialRecord m := by
  rw [record_eq_iff,polynomialRecord_eq_iff]

end Constructor
end CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords
