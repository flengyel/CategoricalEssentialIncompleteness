/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneEquationalOutputPA

/-! # Binary exponentiation with an arbitrary base in PA

Two integers store successive prefixes of the exponent and their powers.
Foundation's block with modulus `i` reads the digits between `i` and
`i²`. The successive moduli are obtained by squaring. A row for a
prefix `a` extends either to `2a` by squaring, or to `2a+1` by
squaring and multiplying by the base.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedPrimePower
open KleeneEquational.Arithmetic

def stepFormula : 𝚺₀.Semisentence 4 := .mkSigma
  “b u A B. ∃ a <⁺ A, !extDef.val a u A ∧ ∃ v <⁺ B, !extDef.val v u B ∧
    ∃ c <⁺ A, !extDef.val c (u*u) A ∧ ∃ w <⁺ B, !extDef.val w (u*u) B ∧
      ((c=2*a ∧ w=v*v) ∨ (c=2*a+1 ∧ w=v*v*b))”

def tableFormula : 𝚺₀.Semisentence 5 := .mkSigma
  “b k i A B. !ppow2Def.val k ∧ !ppow2Def.val i ∧ k≤i ∧
    !extDef.val 1 k A ∧ !extDef.val b k B ∧
    ∀ u<i, (k≤u ∧ !ppow2Def.val u) → !stepFormula.val b u A B”

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

def step (b u A B : M) : Prop :=
  (ext (u^2) A = 2*ext u A ∧ ext (u^2) B = (ext u B)^2) ∨
  (ext (u^2) A = 2*ext u A+1 ∧ ext (u^2) B = (ext u B)^2*b)

def table (b k i A B : M) : Prop :=
  PPow2 k ∧ PPow2 i ∧ k≤i ∧ ext k A=1 ∧ ext k B=b ∧
    ∀ u<i, (k≤u ∧ PPow2 u) → step b u A B

@[simp] theorem stepFormula_eval (b u A B : M) :
    stepFormula.val.Evalb ![b,u,A,B] ↔ step b u A B := by
  simp [stepFormula, step, sq]

@[simp] theorem tableFormula_eval (b k i A B : M) :
    tableFormula.val.Evalb ![b,k,i,A,B] ↔ table b k i A B := by
  simp [tableFormula, table, eq_comm]

theorem power_double (b a : M) : power b (2*a) = (power b a)^2 := by
  rw [two_mul, power_add, sq]

theorem last_power {b k i A B : M} (h : table b k i A B) : ext i B = power b (ext i A) := by
  obtain ⟨hk, hi, hki, hA, hB, hs⟩ := h
  have sound (j : M) : (k≤j ∧ j≤i ∧ PPow2 j) → ext j B = power b (ext j A) := by
    induction j using ISigma1.sigma1_order_induction
    · let P : 𝚺₁.Semiformula M 3 := powerGraph.rew Rew.emb
      let D : 𝚺₀.Semiformula M 3 := extDef.rew Rew.emb
      let Q : 𝚺₀.Semiformula M 1 := ppow2Def.rew Rew.emb
      refine ⟨.mkSigma “j. (&k≤j ∧ j≤&i ∧ !Q.val j) →
        ∃ a v, !D.val a j &A ∧ !D.val v j &B ∧ !P.val v a &b”, ?_⟩
      intro v
      simp [P,D,Q]
    case ind j ih =>
      rintro ⟨hkj, hji, hj⟩
      rcases hkj.eq_or_lt with rfl | hlt
      · rw [hA, hB, show (1:M)=0+1 by simp, power_succ, power_zero, one_mul]
      have hn : j ≠ 2 := ne_of_gt (hk.two_le.trans_lt hlt)
      let u := √j
      have hu : PPow2 u := hj.sqrt hn
      have heq : u^2=j := hj.sq_sqrt_eq hn
      have hus : u<j := sqrt_lt_self_of_one_lt hj.one_lt
      have hku : k≤u := FFL.FirstOrder.Arithmetic.sq_le_sq.mp (by rw [heq]; exact hk.sq_le_of_lt hj hlt)
      have hv := ih u hus ⟨hku, hus.le.trans hji, hu⟩
      rcases hs u (hus.trans_le hji) ⟨hku, hu⟩ with ⟨hc,hw⟩ | ⟨hc,hw⟩
      · rw [←heq, hc, hw, power_double, ←hv]
      · rw [←heq, hc, hw, power_succ, power_double, ←hv]
  exact sound i ⟨hki, le_rfl, hi⟩

theorem append_row {b k i A B a v : M} (h : table b k i A B) (ha : a<i^2) (hv : v<i^2)
    (hd : (a=2*ext i A ∧ v=(ext i B)^2) ∨ (a=2*ext i A+1 ∧ v=(ext i B)^2*b)) :
    table b k (i^2) (Exponential.append (i^2) A a) (Exponential.append (i^2) B v) := by
  obtain ⟨hk, hi, hki, hA, hB, hs⟩ := h
  have hi' := lt_square_of_lt hi.one_lt
  have old (u : M) (hu : PPow2 u) (hul : u≤i) (X x : M) :
      ext u (Exponential.append (i^2) X x) = ext u X :=
    Exponential.ext_append_of_lt hu hi.sq (hul.trans_lt hi') X x
  refine ⟨hk, hi.sq, hki.trans hi'.le, (old _ hk hki _ _).trans hA,
    (old _ hk hki _ _).trans hB, ?_⟩
  rintro u hul ⟨hku, hu⟩
  have hui : u≤i := le_of_not_gt (fun hip => hul.not_ge (hi.sq_le_of_lt hu hip))
  rcases hui.eq_or_lt with rfl | hlt
  · simpa only [step, Exponential.ext_append_last _ _ ha, Exponential.ext_append_last _ _ hv,
      old _ hu le_rfl] using hd
  · simpa only [step, old _ hu hlt.le, old _ hu.sq (hu.sq_le_of_lt hi hlt)] using hs u hlt ⟨hku,hu⟩

end Models
end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedPrimePower
