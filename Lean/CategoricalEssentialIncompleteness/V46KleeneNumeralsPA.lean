/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneEquationalSyntax
public import CategoricalEssentialIncompleteness.V46PrimitiveRecursiveTags

/-! # The historical numeral and its inverse inside PA

Kleene's Df1 and Df11 use the atom numbered 21 and the successor constructor
with symbol 23. Under the prime-power coding the successor operation sends a
code `c` to `2^23 * 3^c`. We define both recursions inside every PA model.
The inverse from Df14 returns the argument when the argument is not a numeral.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment

namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.Arithmetic

def powerBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “y b. y = 1”
  succ := .mkSigma “y old i b. y = old * b”

def powerGraph : 𝚺₁.Semisentence 3 := powerBlueprint.resultDef

def numeralBlueprint : PR.Blueprint 0 where
  zero := .mkSigma “y. y = 21”
  succ := .mkSigma “y old i. ∃ a b, !powerGraph.val a 23 2 ∧ !powerGraph.val b old 3 ∧ y = a*b”

def numeralGraph : 𝚺₁.Semisentence 2 := numeralBlueprint.resultDef

def inverseGraph : 𝚺₁.Semisentence 2 :=
  .mkSigma “y c. !numeralGraph.val c y ∨
    (y = c ∧ ∀ n < c+1, ∃ d, !numeralGraph.val d n ∧ d ≠ c)”

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance
local instance : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (U := 𝗣𝗔) inferInstance
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻 := models_of_subtheory (U := 𝗜𝚺 1) inferInstance

def powerConstruction : PR.Construction M powerBlueprint where
  zero _ := 1
  succ v _ old := old * v 0
  zero_defined := .mk fun v => by simp [powerBlueprint]
  succ_defined := .mk fun v => by simp [powerBlueprint,Fin.isValue]

def power (b n : M) : M := powerConstruction.result ![b] n

@[simp] theorem powerGraph_eval (v n b : M) : powerGraph.val.Evalb ![v,n,b] ↔ v = power b n := by
  simpa [powerGraph, power, Matrix.constant_eq_singleton] using
    (powerConstruction (M := M)).result_defined_iff ![v,n,b]

instance : 𝚺₁-Function₂ (fun n b : M => power b n) via powerGraph :=
  .mk fun v => by
    change powerGraph.val.Evalb v ↔ v 0 = power (v 2) (v 1)
    simpa only [← Matrix.fun_eq_vec_three v] using powerGraph_eval (v 0) (v 1) (v 2)
instance : 𝚺₁-Function₂ (fun n b : M => power b n) := HierarchySymbol.Defined.to_definable powerGraph inferInstance

@[simp] theorem power_zero (b : M) : power b 0 = 1 := by simp [power,powerConstruction]
@[simp] theorem power_succ (b n : M) : power b (n+1) = power b n * b := by simp [power,powerConstruction]

theorem power_pos (b n : M) (hp : 0 < b) : 0 < power b n := by
  induction n using ISigma1.sigma1_succ_induction
  · let H : 𝚺₁.Semiformula M 3 := powerGraph.rew Rew.emb
    exact ⟨.mkSigma “n. ∃ p, !H.val p n &b ∧ 0 < p”, by intro v; simp [H]⟩
  case zero => simp
  case succ n ih => simpa using mul_pos ih hp

theorem lt_power (b n : M) (hp : 1 < b) : n < power b n := by
  induction n using ISigma1.sigma1_succ_induction
  · let H : 𝚺₁.Semiformula M 3 := powerGraph.rew Rew.emb
    exact ⟨.mkSigma “n. ∃ p, !H.val p n &b ∧ n < p”, by intro v; simp [H]⟩
  case zero => simp
  case succ n ih =>
    rw [power_succ]
    have h1 : n+1 ≤ power b n := FFL.FirstOrder.Arithmetic.succ_le_iff_lt.mpr ih
    have h2 : power b n < power b n * b := lt_mul_of_one_lt_right (power_pos b n (by positivity)) hp
    exact lt_of_le_of_lt h1 h2

def numeralConstruction : PR.Construction M numeralBlueprint where
  zero _ := 21
  succ _ _ old := power 2 23 * power 3 old
  zero_defined := .mk fun v => by simp [numeralBlueprint, numeral_eq_natCast_app]
  succ_defined := .mk fun v => by simp [numeralBlueprint,numeral_eq_natCast_app,Fin.isValue]

def numeralValue (n : M) : M := numeralConstruction.result ![] n

@[simp] theorem numeralGraph_eval (v n : M) : numeralGraph.val.Evalb ![v,n] ↔ v = numeralValue n := by
  have hempty : (fun _ : Fin 0 => n) = ![] := Subsingleton.elim _ _
  simpa [numeralGraph, numeralValue, hempty] using (numeralConstruction (M := M)).result_defined_iff ![v,n]

instance : 𝚺₁-Function₁ (numeralValue : M → M) via numeralGraph :=
  .mk fun v => by
    change numeralGraph.val.Evalb v ↔ v 0 = numeralValue (v 1)
    simpa only [← Matrix.fun_eq_vec_two v] using numeralGraph_eval (v 0) (v 1)
instance : 𝚺₁-Function₁ (numeralValue : M → M) := HierarchySymbol.Defined.to_definable numeralGraph inferInstance

@[simp] theorem numeral_zero : numeralValue (0 : M) = 21 := by simp [numeralValue,numeralConstruction]
@[simp] theorem numeral_succ (n : M) :
    numeralValue (n+1) = power 2 23 * power 3 (numeralValue n) := by simp [numeralValue,numeralConstruction]

theorem numeral_lt_succ (n : M) : numeralValue n < numeralValue (n+1) := by
  rw [numeral_succ]
  exact (lt_power 3 (numeralValue n) (by norm_num)).trans_le
    (le_mul_of_one_le_left (by positivity) (FFL.FirstOrder.Arithmetic.pos_iff_one_le.mp
      (power_pos (2 : M) 23 (by norm_num))))

theorem numeral_strictMono : StrictMono (numeralValue : M → M) := by
  intro i j hij
  have hh : ∀ j : M, i < j → numeralValue i < numeralValue j := by
    intro j
    induction j using ISigma1.sigma1_succ_induction
    · definability
    case zero => simp
    case succ j ih =>
      intro h
      rcases lt_or_eq_of_le (FFL.FirstOrder.Arithmetic.lt_succ_iff_le.mp h) with h' | rfl
      · exact lt_trans (ih h') (numeral_lt_succ j)
      · exact numeral_lt_succ i
  exact hh j hij

theorem numeral_lower (n : M) : n ≤ numeralValue n := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ n ih => exact FFL.FirstOrder.Arithmetic.succ_le_iff_lt.mpr (lt_of_le_of_lt ih (numeral_lt_succ n))

theorem inverseGraph_eval (y c : M) : inverseGraph.val.Evalb ![y,c] ↔
    c = numeralValue y ∨ (y=c ∧ ∀ n : M, numeralValue n ≠ c) := by
  simp [inverseGraph, FFL.FirstOrder.Arithmetic.lt_succ_iff_le]
  constructor
  · rintro (h | ⟨h,h'⟩)
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      intro n hn
      exact h' n (by simpa only [←hn] using numeral_lower n) hn
  · rintro (h | ⟨h,h'⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h, fun n _ => h' n⟩

theorem inverse_numeral (n y : M) : inverseGraph.val.Evalb ![y,numeralValue n] ↔ y = n := by
  rw [inverseGraph_eval]
  constructor
  · rintro (h | ⟨_,h⟩)
    · exact numeral_strictMono.injective h.symm
    · exact (h n rfl).elim
  · rintro rfl
    exact Or.inl rfl

theorem inverse_existsUnique (c : M) : ∃! y : M, inverseGraph.val.Evalb ![y,c] := by
  classical
  by_cases h : ∃ n : M, c = numeralValue n
  · obtain ⟨n,rfl⟩ := h
    exact ⟨n,(inverse_numeral _ _).mpr rfl,fun y hy => (inverse_numeral _ _).mp hy⟩
  · have hn : ∀ n : M, numeralValue n ≠ c := fun n he => h ⟨n,he.symm⟩
    exact ⟨c,(inverseGraph_eval _ _).mpr (Or.inr ⟨rfl,hn⟩),fun y hy =>
      ((inverseGraph_eval _ _).mp hy).elim (fun he => (hn y he.symm).elim) And.left⟩

end Models

def numeralLaws : ArithmeticSentence :=
  “(∀ n, ∃! c, !numeralGraph.val c n) ∧ (∀ c, ∃! y, !inverseGraph.val y c) ∧
    ∀ n c y, !numeralGraph.val c n → (!inverseGraph.val y c ↔ y = n)”

theorem numeral_PA : 𝗣𝗔 ⊢ numeralLaws := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simp [models_iff, numeralLaws, inverse_existsUnique]
  rintro n _ y rfl
  exact inverse_numeral n y

theorem power_nat (a n : ℕ) : power a n = a^n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ,ih]

theorem numeralValue_nat (n : ℕ) : numeralValue n = KleeneEquational.numeral n := by
  induction n with
  | zero => exact numeral_zero
  | succ n ih =>
    change numeralValue (n+1) = fixedPair successorSymbol (KleeneEquational.numeral n)
    rw [numeral_succ, fixedPair_value, power_nat, power_nat, ih]

end CategoricalEssentialIncompleteness.V46.KleeneEquational.Arithmetic
