/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneEquationalDeductions

/-! # The value assigned by Df15 at 32

In the original code order, 32 is the singleton tuple whose entry is 5.
The number 5 cannot code an equation or a deduction conclusion. Its exponent
at five is 1, and Df14 gives 1 on that nonnumeral. Thus Kleene's 1952 total
extension can return a nonzero number outside all derivations.
-/

@[expose] public section
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational
open KleeneSystemCodes

private theorem five_tuple : tuple [0,0,1] = 5 := by
  simp [tuple,primeTupleFrom]

private theorem thirtyTwo_tuple : tuple [5] = 32 := by
  simp [tuple,primeTupleFrom]

private theorem five_not_equation : ¬isEquation 5 := by
  intro h
  have ht : component 0 5 = 0 := by rw [←five_tuple]; simp [tuple]
  have hh := congrArg (component 0) h.1
  simp [equation,fixedTriple,tuple,ht,eqSymbol] at hh

theorem zero_not_deduction (z : ℕ) : ¬deduction z 0 := by
  intro h
  rcases (deduction_iff _ _).mp h with hi | ⟨hu,_⟩ | ⟨hb,_,_⟩
  · obtain ⟨_,c,_,hc⟩ := hi
    exact (ne_of_gt (primeTupleFrom_positive 0 [c])) hc.symm
  · exact Nat.not_lt_zero _ (unaryTree_smaller hu)
  · exact Nat.not_lt_zero _ (binaryTree_smaller hb).1

theorem thirtyTwo_not_deduction (z : ℕ) : ¬deduction z 32 := by
  have h0 : component 0 32 = 5 := by rw [←thirtyTwo_tuple]; simp [tuple]
  have h1 : component 1 32 = 0 := by rw [←thirtyTwo_tuple]; simp [tuple]
  intro h
  rcases (deduction_iff _ _).mp h with hi | ⟨_,hu⟩ | ⟨_,hb,_⟩
  · obtain ⟨hz,c,hc,hs⟩ := hi
    have hh := congrArg (component 0) hs
    have he : 5=c := by simpa [h0,tuple] using hh
    exact five_not_equation (he ▸ hz.2.2 c hc)
  · exact zero_not_deduction z (h1 ▸ hu)
  · exact zero_not_deduction z (h1 ▸ hb)

theorem rawOutput_thirtyTwo : rawOutput 32=1 := by
  have h0 : component 0 32 = 5 := by rw [←thirtyTwo_tuple]; simp [tuple]
  have h2 : component 2 5 = 1 := by rw [←five_tuple]; simp [tuple]
  rw [rawOutput,h0,h2]
  apply inverseNumeral_default
  rintro ⟨i,_,hi⟩
  have hlo : 23 ≤ numeral i :=
    (indexedSymbol_increasing zeroSymbol successorSymbol).monotone (Nat.zero_le i)
  omega

end CategoricalEssentialIncompleteness.V46.KleeneEquational
