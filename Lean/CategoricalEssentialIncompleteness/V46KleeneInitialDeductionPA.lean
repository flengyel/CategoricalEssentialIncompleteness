/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneSystemMembershipPA
public import CategoricalEssentialIncompleteness.V46KleeneDeductionClosurePA

/-! # The initial clause of Kleene's Df12

An initial deduction from an equation system has one node. Its code is
two raised to the code of a member of the system. The zeroth prime coordinate
recovers that member in every model of PA.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment

namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
open KleeneEquational.Arithmetic
open PrimitiveRecursiveTags

def initialFormula (B : 𝚫₁.Semisentence 2) (P A : 𝚺₁.Semisentence 3) :
    𝚫₁.Semisentence 2 := .mkDelta
  (.mkSigma “z w. ∃ c, !B.sigma.val z c ∧ !P.val w c 2”)
  (.mkPi “z w. ∀ c k, !A.val c 0 w → !P.val k c 2 → !B.pi.val z c ∧ w=k”)

def initialTest : 𝚫₁.Semisentence 2 := initialFormula memberTest powerGraph componentGraph

def initialSentence (I B : 𝚫₁.Semisentence 2) (P A : 𝚺₁.Semisentence 3) :
    ArithmeticSentence :=
  “(∀ z w, !I.sigma.val z w ↔ !I.pi.val z w) ∧
   (∀ c w, !P.val w c 2 → !A.val c 0 w) ∧
   ∀ z c w, !P.val w c 2 → (!I.sigma.val z w ↔ !B.sigma.val z c)”

def initialLaws : ArithmeticSentence := initialSentence initialTest memberTest powerGraph componentGraph

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

theorem coordinate_zero_eq_root (w : M) : coordinate 0 w = Rules.root w := by
  apply (Rules.root_iff _ _).mp
  simpa only [prime_zero] using coordinate_spec (0 : M) w

theorem coordinate_zero_power (c : M) : coordinate 0 (power 2 c) = c := by
  have h : ¬(2:M) ∣ 1 := (natPrime_cast 2 (by decide) (M := M)).not_dvd_one
  have hc : exponentGraph.val.Evalb ![c,(2:M),power 2 c] :=
    (exponentGraph_eval _ _ _).mpr (.inr ⟨power_pos 2 c (by norm_num),1,(mul_one _).symm,h⟩)
  have ha := coordinate_spec (0 : M) (power 2 c)
  rw [prime_zero] at ha
  exact (exponent_existsUnique (2:M) (power 2 c) (by norm_num)).unique ha hc

def isInitial (z w : M) : Prop :=
  memberAt z (coordinate 0 w) ∧ w = power 2 (coordinate 0 w)

theorem isInitial_iff (z w : M) : isInitial z w ↔ ∃ c, memberAt z c ∧ w = power 2 c := by
  constructor
  · intro h
    exact ⟨coordinate 0 w,h⟩
  · rintro ⟨c,h,rfl⟩
    simpa only [isInitial,coordinate_zero_power,eq_self_iff_true,and_true] using h

theorem isInitial_power (z c : M) : isInitial z (power 2 c) ↔ memberAt z c := by
  simp only [isInitial,coordinate_zero_power,and_true]

private theorem initialFormula_sigma (B : 𝚫₁.Semisentence 2) (P A : 𝚺₁.Semisentence 3)
    (hb : ∀ z c : M, B.sigma.val.Evalb ![z,c] ↔ memberAt z c)
    (hp : ∀ v c b : M, P.val.Evalb ![v,c,b] ↔ v=power b c) (z w : M) :
    (initialFormula B P A).sigma.val.Evalb ![z,w] ↔ isInitial z w := by
  simpa [initialFormula,hb,hp] using (isInitial_iff z w).symm

private theorem initialFormula_pi (B : 𝚫₁.Semisentence 2) (P A : 𝚺₁.Semisentence 3)
    (hb : ∀ z c : M, B.pi.val.Evalb ![z,c] ↔ memberAt z c)
    (hp : ∀ v c b : M, P.val.Evalb ![v,c,b] ↔ v=power b c)
    (ha : ∀ c i w : M, A.val.Evalb ![c,i,w] ↔ c=coordinate i w) (z w : M) :
    (initialFormula B P A).pi.val.Evalb ![z,w] ↔ isInitial z w := by
  simp [initialFormula,hb,hp,ha,isInitial]

@[simp] theorem initial_sigma (z w : M) : initialTest.sigma.val.Evalb ![z,w] ↔ isInitial z w :=
  initialFormula_sigma memberTest powerGraph componentGraph member_sigma powerGraph_eval z w

@[simp] theorem initial_pi (z w : M) : initialTest.pi.val.Evalb ![z,w] ↔ isInitial z w :=
  initialFormula_pi memberTest powerGraph componentGraph member_pi powerGraph_eval componentGraph_eval z w

private theorem initialSentence_eval (I B : 𝚫₁.Semisentence 2) (P A : 𝚺₁.Semisentence 3)
    (his : ∀ z w : M, I.sigma.val.Evalb ![z,w] ↔ isInitial z w)
    (hip : ∀ z w : M, I.pi.val.Evalb ![z,w] ↔ isInitial z w)
    (hb : ∀ z c : M, B.sigma.val.Evalb ![z,c] ↔ memberAt z c)
    (hp : ∀ v c b : M, P.val.Evalb ![v,c,b] ↔ v=power b c)
    (ha : ∀ c i w : M, A.val.Evalb ![c,i,w] ↔ c=coordinate i w) :
    M↓[ℒₒᵣ] ⊧ initialSentence I B P A := by
  simp [models_iff,initialSentence,his,hip,hb,hp,ha,coordinate_zero_power,isInitial_power]

theorem isLeaf_power (z c : M) :
    Rules.isLeaf z (power 2 c) ↔ interpret Rules.member ⟪z,c⟫ = 1 := by
  have hr : Rules.root (power 2 c) = c :=
    (coordinate_zero_eq_root (power 2 c)).symm.trans (coordinate_zero_power c)
  simp only [Rules.isLeaf,hr,and_true]

/-- Agreement of the two initial-deduction relations detects agreement of the
two membership predicates on every system and equation in the model. -/
theorem initial_agreement_iff :
    (∀ z w : M, isInitial z w ↔ Rules.isLeaf z w) ↔
    (∀ z c : M, memberAt z c ↔ interpret Rules.member ⟪z,c⟫ = 1) := by
  constructor
  · intro h z c
    exact (isInitial_power z c).symm.trans ((h z (power 2 c)).trans (isLeaf_power z c))
  · intro h z w
    unfold isInitial Rules.isLeaf
    rw [coordinate_zero_eq_root, h]

end Models

theorem isInitial_nat (z w : ℕ) : isInitial z w ↔ initialDeduction z w := by
  rw [isInitial_iff]
  simp only [memberAt_nat,power_nat,systemMember,initialDeduction]
  have ht (c : ℕ) : tuple [c] = 2^c := by simp [tuple,KleeneSystemCodes.primeTupleFrom]
  constructor
  · rintro ⟨c,⟨hz,hc⟩,hw⟩
    exact ⟨hz,c,hc,hw.trans (ht c).symm⟩
  · rintro ⟨hz,c,hc,hw⟩
    exact ⟨c,⟨hz,hc⟩,hw.trans (ht c)⟩

theorem initial_agreement_nat (z w : ℕ) : isInitial z w ↔ Rules.isLeaf z w :=
  (isInitial_nat z w).trans (Rules.isLeaf_nat z w).symm

theorem initial_PA : 𝗣𝗔 ⊢ initialLaws := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  exact initialSentence_eval initialTest memberTest powerGraph componentGraph
    (initial_sigma (M := M)) initial_pi member_sigma powerGraph_eval componentGraph_eval

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
