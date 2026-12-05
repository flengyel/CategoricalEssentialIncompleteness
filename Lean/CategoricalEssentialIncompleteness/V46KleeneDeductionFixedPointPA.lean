/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneDeductionNodesPA

/-! # Df12 for the literal membership and inference tests

The fixed point uses Df6 at a leaf and Df9 or Df10 at an internal node
(Kleene, §56, pp. 278–279). Every premise of an internal node has a smaller
code. This supplies finite support in each PA model and gives an ordinary
strong-induction proof of agreement with the numerical deduction predicate.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates

def deductionCore (I U : 𝚫₁.Semisentence 2) (B : 𝚫₁.Semisentence 3) : 𝚫₁.Semisentence 3 := .mkDelta
  (.mkSigma “w C z. !I.sigma.val z w ∨
    (∃ s<w, !U.sigma.val w s ∧ s∈C) ∨
    (∃ s<w, ∃ t<w, !B.sigma.val w s t ∧ s∈C ∧ t∈C)”)
  (.mkPi “w C z. !I.pi.val z w ∨
    (∃ s<w, !U.pi.val w s ∧ s∈C) ∨
    (∃ s<w, ∃ t<w, !B.pi.val w s t ∧ s∈C ∧ t∈C)”)

def deductionBlueprint : Fixpoint.Blueprint 1 where
  core := deductionCore initialTest unaryNodeTest binaryNodeTest

abbrev deductionTest := deductionBlueprint.fixpointDefΔ₁

def deductionSentence (D I U : 𝚫₁.Semisentence 2) (B : 𝚫₁.Semisentence 3) : ArithmeticSentence :=
  “(∀ w z, !D.sigma.val w z ↔ !D.pi.val w z) ∧
    ∀ w z, !D.sigma.val w z ↔ (!I.sigma.val z w ∨
      (∃ s<w, !U.sigma.val w s ∧ !D.sigma.val s z) ∨
      (∃ s<w, ∃ t<w, !B.sigma.val w s t ∧ !D.sigma.val s z ∧ !D.sigma.val t z))”

def deductionLaws : ArithmeticSentence := deductionSentence deductionTest initialTest unaryNodeTest binaryNodeTest

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance deductionISigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

def deductionRule (z : M) (C : Set M) (w : M) : Prop :=
  isInitial z w ∨ (∃ s<w, (s=coordinate 1 w ∧ unaryNode w s) ∧ s∈C) ∨
    ∃ s<w, ∃ t<w, (s=coordinate 1 w ∧ t=coordinate 2 w ∧ binaryNode w s t) ∧ s∈C ∧ t∈C

private theorem deductionCore_sigma (I U : 𝚫₁.Semisentence 2) (B : 𝚫₁.Semisentence 3)
    (hi : ∀ z w : M, I.sigma.val.Evalb ![z,w] ↔ isInitial z w)
    (hu : ∀ w s : M, U.sigma.val.Evalb ![w,s] ↔ s=coordinate 1 w ∧ unaryNode w s)
    (hb : ∀ w s t : M, B.sigma.val.Evalb ![w,s,t] ↔
      s=coordinate 1 w ∧ t=coordinate 2 w ∧ binaryNode w s t) (w C z : M) :
    (deductionCore I U B).sigma.val.Evalb ![w,C,z] ↔ deductionRule z {i | i∈C} w := by
  simp [deductionCore,deductionRule,hi,hu,hb]

private theorem deductionCore_pi (I U : 𝚫₁.Semisentence 2) (B : 𝚫₁.Semisentence 3)
    (hi : ∀ z w : M, I.pi.val.Evalb ![z,w] ↔ isInitial z w)
    (hu : ∀ w s : M, U.pi.val.Evalb ![w,s] ↔ s=coordinate 1 w ∧ unaryNode w s)
    (hb : ∀ w s t : M, B.pi.val.Evalb ![w,s,t] ↔
      s=coordinate 1 w ∧ t=coordinate 2 w ∧ binaryNode w s t) (w C z : M) :
    (deductionCore I U B).pi.val.Evalb ![w,C,z] ↔ deductionRule z {i | i∈C} w := by
  simp [deductionCore,deductionRule,hi,hu,hb]

def deductionConstruction : Fixpoint.Construction M deductionBlueprint where
  Φ v C w := deductionRule (v 0) C w
  defined := .mk ⟨by
    intro v
    simpa only [deductionBlueprint,←Matrix.fun_eq_vec_three] using
      (deductionCore_sigma initialTest unaryNodeTest binaryNodeTest
        initial_sigma unaryNode_sigma binaryNode_sigma (v 0) (v 1) (v 2)).trans
        (deductionCore_pi initialTest unaryNodeTest binaryNodeTest
          initial_pi unaryNode_pi binaryNode_pi (v 0) (v 1) (v 2)).symm,
    by
    intro v
    change deductionBlueprint.core.sigma.val.Evalb v ↔ deductionRule (v 2) {i | i∈v 1} (v 0)
    simpa only [deductionBlueprint,←Matrix.fun_eq_vec_three] using
      deductionCore_sigma initialTest unaryNodeTest binaryNodeTest
        initial_sigma unaryNode_sigma binaryNode_sigma (v 0) (v 1) (v 2)⟩
  monotone := by
    rintro C D h _ w (hi | ⟨s,hs,hu,hc⟩ | ⟨s,hs,t,ht,hb,hc,hd⟩)
    · exact .inl hi
    · exact .inr (.inl ⟨s,hs,hu,h hc⟩)
    · exact .inr (.inr ⟨s,hs,t,ht,hb,h hc,h hd⟩)

instance : (deductionConstruction (M := M)).StrongFinite where
  strong_finite := by
    rintro C v w (hi | ⟨s,hs,hu,hc⟩ | ⟨s,hs,t,ht,hb,hc,hd⟩)
    · exact .inl hi
    · exact .inr (.inl ⟨s,hs,hu,hc,hs⟩)
    · exact .inr (.inr ⟨s,hs,t,ht,hb,⟨hc,hs⟩,hd,ht⟩)

def derives (z w : M) : Prop := deductionConstruction.Fixpoint ![z] w

theorem derives_rule (z w : M) : derives z w ↔ deductionRule z {i | derives z i} w :=
  deductionConstruction.case

theorem derives_iff (z w : M) : derives z w ↔ isInitial z w ∨
    (unaryNode w (coordinate 1 w) ∧ derives z (coordinate 1 w)) ∨
    (binaryNode w (coordinate 1 w) (coordinate 2 w) ∧ derives z (coordinate 1 w) ∧ derives z (coordinate 2 w)) := by
  rw [derives_rule]
  constructor
  · rintro (hi | ⟨s,_,⟨rfl,hu⟩,hs⟩ | ⟨s,_,t,_,⟨rfl,rfl,hb⟩,hs,ht⟩)
    · exact .inl hi
    · exact .inr (.inl ⟨hu,hs⟩)
    · exact .inr (.inr ⟨hb,hs,ht⟩)
  · rintro (hi | ⟨hu,hs⟩ | ⟨hb,hs,ht⟩)
    · exact .inl hi
    · exact .inr (.inl ⟨_,coordinate_lt (unaryNode_pos hu) 1,⟨rfl,hu⟩,hs⟩)
    · have hw := binaryNode_pos hb
      exact .inr (.inr ⟨_,coordinate_lt hw 1,_,coordinate_lt hw 2,⟨rfl,rfl,hb⟩,hs,ht⟩)

@[simp] theorem deduction_sigma (w z : M) : deductionTest.sigma.val.Evalb ![w,z] ↔ derives z w :=
  (deductionConstruction (M := M)).fixpoint_definedΔ₁.iff

@[simp] theorem deduction_pi (w z : M) : deductionTest.pi.val.Evalb ![w,z] ↔ derives z w :=
  ((deductionConstruction (M := M)).fixpoint_definedΔ₁.proper.iff' ![w,z]).trans (deduction_sigma w z)

private theorem deductionSentence_eval (D I U : 𝚫₁.Semisentence 2) (B : 𝚫₁.Semisentence 3)
    (hds : ∀ w z : M, D.sigma.val.Evalb ![w,z] ↔ derives z w)
    (hdp : ∀ w z : M, D.pi.val.Evalb ![w,z] ↔ derives z w)
    (hi : ∀ z w : M, I.sigma.val.Evalb ![z,w] ↔ isInitial z w)
    (hu : ∀ w s : M, U.sigma.val.Evalb ![w,s] ↔ s=coordinate 1 w ∧ unaryNode w s)
    (hb : ∀ w s t : M, B.sigma.val.Evalb ![w,s,t] ↔
      s=coordinate 1 w ∧ t=coordinate 2 w ∧ binaryNode w s t) :
    M↓[ℒₒᵣ] ⊧ deductionSentence D I U B := by
  have h (w z : M) := derives_rule z w
  simpa [models_iff,deductionSentence,hds,hdp,hi,hu,hb,deductionRule] using h

end Models

theorem derives_nat (z w : ℕ) : derives z w ↔ deduction z w := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    rw [derives_iff,deduction_iff,isInitial_nat,unaryNode_nat,binaryNode_nat,coordinate_nat,coordinate_nat]
    exact or_congr Iff.rfl (or_congr
      (and_congr_right fun hu => ih _ (unaryTree_smaller hu))
      (and_congr_right fun hb => and_congr (ih _ (binaryTree_smaller hb).1) (ih _ (binaryTree_smaller hb).2)))

theorem deduction_PA : 𝗣𝗔 ⊢ deductionLaws := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  exact deductionSentence_eval deductionTest initialTest unaryNodeTest binaryNodeTest
    (deduction_sigma (M := M)) deduction_pi initial_sigma unaryNode_sigma binaryNode_sigma

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
