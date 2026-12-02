/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneDeductionRulesPA
public import Foundation.FirstOrder.Arithmetic.HFS.Fixpoint

/-! # Kleene's Df12 inside PA

A deduction from the equation system numbered `z` is a leaf drawn from
that system, a unary inference from an earlier deduction, or a binary
inference from two earlier deductions. The fixed point of these clauses
has equivalent existential and universal arithmetic definitions. The
children of a tree keep their original raw Gödel numbers.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.Rules
open PrimitiveRecursiveTags
open KleeneEquational.Arithmetic

def deductionBlueprint : Fixpoint.Blueprint 1 where
  core := .mkDelta
    (.mkSigma “w C z.
      (∃ i k, !leafData.val i k w z ∧ i=1 ∧ w=k) ∨
      (∃ i s k, !unaryData.val i s k w ∧ i=1 ∧ w=k ∧ s<w ∧ s∈C) ∨
      (∃ i s t k, !binaryData.val i s t k w ∧ i=1 ∧ w=k ∧ s<w ∧ t<w ∧ s∈C ∧ t∈C)”)
    (.mkPi “w C z.
      (∀ i k, !leafData.val i k w z → i=1 ∧ w=k) ∨
      (∀ i s k, !unaryData.val i s k w → i=1 ∧ w=k ∧ s<w ∧ s∈C) ∨
      (∀ i s t k, !binaryData.val i s t k w → i=1 ∧ w=k ∧ s<w ∧ t<w ∧ s∈C ∧ t∈C)”)

abbrev deductionGraph := deductionBlueprint.fixpointDefΔ₁

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

def isLeaf (z w : M) : Prop :=
  interpret member ⟪z,root w⟫ = 1 ∧ w=power 2 (root w)
def isUnary (w : M) : Prop :=
  interpret unary ⟪root w,root (left w)⟫ = 1 ∧ w=power 2 (root w)*power 3 (left w) ∧ left w < w
def isBinary (w : M) : Prop :=
  interpret binary ⟪root w,⟪root (left w),root (right w)⟫⟫ = 1 ∧
  w=deductionNumber (root w) (left w) (right w) ∧ left w < w ∧ right w < w

def rule (z : M) (C : Set M) (w : M) : Prop :=
  isLeaf z w ∨ (isUnary w ∧ left w ∈ C) ∨ (isBinary w ∧ left w ∈ C ∧ right w ∈ C)

private theorem core_sigma (w C z : M) : deductionBlueprint.core.sigma.val.Evalb ![w,C,z] ↔
    rule z {x | x∈C} w := by
  simp [deductionBlueprint,Matrix.comp_vecCons'',leafData_eval,unaryData_eval,binaryData_eval,
    rule,isLeaf,isUnary,isBinary,and_assoc]

private theorem core_pi (w C z : M) : deductionBlueprint.core.pi.val.Evalb ![w,C,z] ↔
    rule z {x | x∈C} w := by
  simp [deductionBlueprint,Matrix.comp_vecCons'',leafData_eval,unaryData_eval,binaryData_eval,
    rule,isLeaf,isUnary,isBinary,and_assoc]

  apply or_congr Iff.rfl (or_congr Iff.rfl ?_)
  constructor
  · intro h
    exact h _ _ _ _ rfl rfl rfl rfl
  · intro h
    rintro _ _ _ _ rfl rfl rfl rfl
    exact h

def deductionConstruction : Fixpoint.Construction M deductionBlueprint where
  Φ v C w := rule (v 0) C w
  defined := .mk ⟨by
    intro v
    simpa only [←Matrix.fun_eq_vec_three] using
      (core_sigma (v 0) (v 1) (v 2)).trans (core_pi (v 0) (v 1) (v 2)).symm,
    by
    intro v
    change deductionBlueprint.core.sigma.val.Evalb v ↔ rule (v 2) {x | x∈v 1} (v 0)
    simpa only [←Matrix.fun_eq_vec_three] using core_sigma (v 0) (v 1) (v 2)⟩
  monotone := by
    rintro C D h _ w (h | ⟨hu,hs⟩ | ⟨hb,hs,ht⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hu,h hs⟩)
    · exact Or.inr (Or.inr ⟨hb,h hs,h ht⟩)

instance : (deductionConstruction (M := M)).StrongFinite where
  strong_finite := by
    rintro C v w (h | ⟨hu,hs⟩ | ⟨hb,hs,ht⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hu,hs,hu.2.2⟩)
    · exact Or.inr (Or.inr ⟨hb,⟨hs,hb.2.2.1⟩,⟨ht,hb.2.2.2⟩⟩)

def derives (z w : M) : Prop := deductionConstruction.Fixpoint ![z] w

theorem derives_iff (z w : M) : derives z w ↔ isLeaf z w ∨
    (isUnary w ∧ derives z (left w)) ∨
    (isBinary w ∧ derives z (left w) ∧ derives z (right w)) :=
  deductionConstruction.case

theorem deductionGraph_sigma (w z : M) : deductionGraph.sigma.val.Evalb ![w,z] ↔ derives z w :=
  (deductionConstruction (M := M)).fixpoint_definedΔ₁.iff

theorem deductionGraph_pi (w z : M) : deductionGraph.pi.val.Evalb ![w,z] ↔ derives z w :=
  ((deductionConstruction (M := M)).fixpoint_definedΔ₁.proper.iff' ![w,z]).trans (deductionGraph_sigma w z)

end Models

theorem isLeaf_nat (z w : ℕ) : isLeaf z w ↔ initialDeduction z w := by
  simp only [isLeaf,member,binaryCode_nat,root_nat,power_nat,systemMember,initialDeduction]
  constructor
  · rintro ⟨⟨hz,hc⟩,hw⟩
    exact ⟨hz,component 0 w,hc,by simpa [tuple,KleeneSystemCodes.primeTupleFrom] using hw⟩
  · rintro ⟨hz,c,hc,rfl⟩
    have hr : component 0 (tuple [c]) = c := by simp [tuple]
    rw [hr]
    exact ⟨⟨hz,hc⟩,by simp [tuple,KleeneSystemCodes.primeTupleFrom]⟩

theorem isUnary_nat (w : ℕ) : isUnary w ↔ unaryTree w := by
  simp only [isUnary,unary,binaryCode_nat,root_nat,left_nat,power_nat,unaryTree,fixedPair_value]
  exact ⟨fun ⟨hi,hw,_⟩ => ⟨hw,hi⟩,fun ⟨hw,hi⟩ => ⟨hi,hw,unaryTree_smaller ⟨by simpa [fixedPair_value] using hw,hi⟩⟩⟩

theorem isBinary_nat (w : ℕ) : isBinary w ↔ binaryTree w := by
  have hv (a b c : ℕ) : fixedTriple a b c = 2^a*(3^b*5^c) := by
    simp [fixedTriple,tuple,KleeneSystemCodes.primeTupleFrom]
  simp only [isBinary,binary,ternaryCode_nat,root_nat,left_nat,right_nat,deductionNumber,power_nat,binaryTree,hv]
  exact ⟨fun ⟨hi,hw,_⟩ => ⟨hw,hi⟩,fun ⟨hw,hi⟩ =>
    ⟨hi,hw,binaryTree_smaller ⟨by simpa [hv] using hw,hi⟩⟩⟩

theorem derives_nat (z w : ℕ) : derives z w ↔ deduction z w := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    rw [derives_iff,deduction_iff,isLeaf_nat,isUnary_nat,isBinary_nat,left_nat,right_nat]
    exact or_congr Iff.rfl (or_congr
      (and_congr_right fun h => ih _ (unaryTree_smaller h))
      (and_congr_right fun h => and_congr (ih _ (binaryTree_smaller h).1) (ih _ (binaryTree_smaller h).2)))

end CategoricalEssentialIncompleteness.V46.KleeneEquational.Rules
