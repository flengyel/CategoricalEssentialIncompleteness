/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneBoundedPrimePowerCertificates
public import CategoricalEssentialIncompleteness.V46KleeneSystemCoordinatesPA

/-! # Bounded formulas for the power of a base and a prime valuation

Both tables for a positive power `y` are bounded by the square of the
last modulus, which is at most `y⁴`. At a positive number `n` each
factor of a decomposition `n=pʲm` is at most `n`. This gives a bounded
test for Kleene's exponent of an actual prime divisor on the original
number, including his convention at zero.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedPrimePower
open KleeneEquational.Arithmetic

def powerFormula (T : 𝚺₀.Semisentence 5) : 𝚺₀.Semisentence 3 := .mkSigma
  “y a b. (a=0 ∧ y=1) ∨ ∃ k <⁺ (y*y)*(y*y), ∃ i <⁺ (y*y)*(y*y),
    ∃ A<i*i, ∃ B<i*i, !T.val b k i A B ∧ !extDef.val a i A ∧ !extDef.val y i B”

def test : 𝚺₀.Semisentence 3 := powerFormula tableFormula

def valuationFormula (P : 𝚺₀.Semisentence 3) : 𝚺₀.Semisentence 3 := .mkSigma
  “j p n. (n=0 ∧ j=0) ∨ (0<n ∧ ∃ h <⁺ n, !P.val h j p ∧
    ∃ m <⁺ n, n=h*m ∧ ¬p∣m)”

def valuation : 𝚺₀.Semisentence 3 := valuationFormula test

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

private theorem powerFormula_eval (T : 𝚺₀.Semisentence 5)
    (ht : ∀ b k i A B : M, T.val.Evalb ![b,k,i,A,B] ↔ table b k i A B) (y a b : M) :
    (powerFormula T).val.Evalb ![y,a,b] ↔ (a=0 ∧ y=1) ∨
    ∃ k ≤ (y^2)^2, ∃ i ≤ (y^2)^2, ∃ A<i^2, ∃ B<i^2,
      table b k i A B ∧ a=ext i A ∧ y=ext i B := by
  simp [powerFormula,ht,sq,Matrix.comp_vecCons'']

theorem test_eval (b a y : M) (hb : 1<b) : test.val.Evalb ![y,a,b] ↔ y=power b a := by
  rw [test, powerFormula_eval tableFormula tableFormula_eval]
  constructor
  · rintro (⟨rfl,rfl⟩ | ⟨k,_,i,_,A,_,B,_,ht,rfl,rfl⟩)
    · exact (power_zero _).symm
    · exact last_power ht
  · rintro rfl
    by_cases ha : a=0
    · exact .inl ⟨ha,by simp [ha]⟩
    · obtain ⟨k,i,A,B,ht,hA,hB,_,hi,ha,hv⟩ :=
        power_certificate b a hb (pos_iff_ne_zero.mpr ha)
      exact .inr ⟨k,ht.2.2.1.trans hi,i,hi,A,ha,B,hv,ht,hA.symm,hB.symm⟩

private theorem valuationFormula_eval (P : 𝚺₀.Semisentence 3) (p j n : M)
    (hp : ∀ h : M, P.val.Evalb ![h,j,p] ↔ h=power p j) :
    (valuationFormula P).val.Evalb ![j,p,n] ↔ (n=0 ∧ j=0) ∨
      (0<n ∧ power p j ≤ n ∧ ∃ m ≤ n, n=power p j*m ∧ ¬p∣m) := by
  simp [valuationFormula,hp]

theorem valuation_eval (p j n : M) (hp : 1<p) :
    valuation.val.Evalb ![j,p,n] ↔ exponentGraph.val.Evalb ![j,p,n] := by
  rw [valuation, valuationFormula_eval test _ _ _ (fun h => test_eval p j h hp), exponentGraph_eval]
  apply or_congr Iff.rfl
  apply and_congr_right
  intro hn
  constructor
  · rintro ⟨_,m,_,he,hm⟩
    exact ⟨m,he,hm⟩
  · rintro ⟨m,he,hm⟩
    have hpos := power_pos p j (_root_.zero_lt_one.trans hp)
    have hmpos : 0<m := pos_iff_ne_zero.mpr (fun hz => hn.ne' (he.trans (by rw [hz,mul_zero])))
    refine ⟨(le_mul_of_one_le_right hpos.le (FFL.FirstOrder.Arithmetic.pos_iff_one_le.mp hmpos)).trans_eq he.symm,
      m, ?_, he, hm⟩
    exact (le_mul_of_one_le_left hmpos.le (FFL.FirstOrder.Arithmetic.pos_iff_one_le.mp hpos)).trans_eq he.symm

theorem prime_coordinate (i j n : M) :
    valuation.val.Evalb ![j,primeAt i,n] ↔ j=coordinate i n := by
  rw [valuation_eval _ _ _ (primeAt_isPrime i).1]
  have h := exponent_existsUnique (primeAt i) n (primeAt_isPrime i).1
  exact ⟨fun hj => h.unique hj (coordinate_spec i n), fun hj => hj ▸ coordinate_spec i n⟩

end Models

def valuationLaw (V : 𝚺₀.Semisentence 3) (E : 𝚺₁.Semisentence 3) : ArithmeticSentence :=
  “∀ p j n, 1<p → (!V.val j p n ↔ !E.val j p n)”

theorem valuation_PA : 𝗣𝗔 ⊢ valuationLaw valuation exponentGraph := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simpa [models_iff,valuationLaw] using (valuation_eval (M := M))

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedPrimePower
