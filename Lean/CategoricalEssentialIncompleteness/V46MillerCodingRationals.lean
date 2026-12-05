/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46MillerCodingUnanimity
public import CategoricalEssentialIncompleteness.V46MillerRationalCodes

/-! # Occurrences of rational outputs

For the enumeration of rational outputs in §9, effective search chooses a correct index
for each rational in the canonical coding.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace CategoricalEssentialIncompleteness.V46.Miller.Coding

private def posNum (j : ℕ) := if (Nat.unpair j).1 % 2 = 0 then (Nat.unpair j).1 / 2 else 0
private def negNum (j : ℕ) := if (Nat.unpair j).1 % 2 = 0 then 0 else (Nat.unpair j).1 / 2 + 1
private def denom (j : ℕ) := (Nat.unpair j).2 + 1

private theorem rationalValue (j : ℕ) :
    Rationals.q j = ((posNum j : ℚ) - negNum j) / denom j := by
  by_cases h : (Nat.unpair j).1 % 2 = 0 <;>
    simp only [Rationals.q, Rationals.signed, posNum, negNum, denom, h, ite_false, ite_true,
      Int.cast_neg, Int.cast_natCast, Nat.cast_zero, sub_zero, zero_sub]

private def cross (i j : ℕ) := posNum i * denom j + negNum j * denom i

private theorem cross_iff (i j : ℕ) :
    cross i j = cross j i ↔ Rationals.q i = Rationals.q j := by
  have di : (denom i : ℚ) ≠ 0 := by dsimp [denom]; positivity
  have dj : (denom j : ℚ) ≠ 0 := by dsimp [denom]; positivity
  rw [rationalValue, rationalValue, div_eq_div_iff di dj]
  have qcross : cross i j = cross j i ↔
      (posNum i : ℚ) * denom j + negNum j * denom i =
        posNum j * (denom i : ℚ) + negNum i * denom j := by
    unfold cross
    norm_cast
  rw [qcross]
  ring_nf
  constructor <;> intro h <;> linarith

private theorem cross_primrec : Primrec₂ cross := by
  have u := Primrec.fst.comp Primrec.unpair
  have even : PrimrecPred (fun k : ℕ => (Nat.unpair k).1 % 2 = 0) :=
    Primrec.eq.comp (Primrec.nat_mod.comp u (.const 2)) (.const 0)
  have half := Primrec.nat_div.comp u (Primrec.const 2)
  have pos : Primrec posNum := Primrec.ite even half (.const 0)
  have neg : Primrec negNum := Primrec.ite even (.const 0) (Primrec.nat_add.comp half (.const 1))
  have den : Primrec denom := Primrec.nat_add.comp (Primrec.snd.comp Primrec.unpair) (.const 1)
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (pos.comp .fst) (den.comp .snd))
    (Primrec.nat_mul.comp (neg.comp .snd) (den.comp .fst))

/-- Equality of rational values is primitive recursive on numerical codes,
including distinct codes for the same fraction. -/
theorem rationalEq_primrec : PrimrecPred (fun x : ℕ × ℕ => Rationals.q x.1 = Rationals.q x.2) :=
  (Primrec.eq.comp cross_primrec (cross_primrec.comp Primrec.snd Primrec.fst)).of_eq
    (fun x => cross_iff x.1 x.2)

/-- Search selects one output index from an arbitrary recursive enumeration for
each canonical rational code. The specification asks for equality of values. -/
theorem rationalOutput {q : ℕ → ℚ} (onto : Function.Surjective q)
    {given : ℕ → ℕ} (hg : Computable given) (he : ∀ n, Rationals.q (given n) = q n) :
    ∃ out : ℕ → ℕ, Computable out ∧ ∀ k, q (out k) = Rationals.q k := by
  let P (k n : ℕ) := Rationals.q (given n) = Rationals.q k
  have hP : ComputablePred (fun x : ℕ × ℕ => P x.1 x.2) :=
    by
      obtain ⟨f,hf,heq⟩ := ComputablePred.computable_iff.mp rationalEq_primrec.computablePred
      refine ComputablePred.computable_iff.mpr
        ⟨_, hf.comp (Computable.pair (hg.comp Computable.snd) Computable.fst), ?_⟩
      funext x
      exact congrFun heq (given x.2,x.1)
  have ex (k : ℕ) : ∃ n, P k n := by
    obtain ⟨n,hn⟩ := onto (Rationals.q k)
    exact ⟨n,(he n).trans hn⟩
  exact ⟨fun k => Nat.find (ex k), Computable.find hP ex,
    fun k => (he _).symm.trans (Nat.find_spec (ex k))⟩

end CategoricalEssentialIncompleteness.V46.Miller.Coding
