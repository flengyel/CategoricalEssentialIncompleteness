/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46SyntaxRecordMembership

/-! # The two-sorted polynomial record carrier in Proposition 6.5 -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FailureOfComposition.CodedObjectMembership
namespace CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords
open SyntacticPredicates SyntacticSyntax SyntacticSyntax.Coding Constructor

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable (V : Carrier) (σ π : ℕ → Carrier) (d : ℕ)

abbrev termShape := SyntaxPolynomial.termExpression V σ d
abbrev formulaShape := SyntaxPolynomial.formulaExpression V π d

theorem record_branches (r : M) : (recordCarrier (termShape V σ d) (formulaShape V π d)).val.Evalb ![r] ↔
    (∃ s : M, r = ⟪s,0⟫ ∧ Erased (termShape V σ d) s) ∨
    (∃ s : M, r = ⟪s,1⟫ ∧ Erased (formulaShape V π d) s) := by
  simp [recordCarrier,Erased]

theorem polynomialRecord_allowed (c : Constructor d) (l : M) (hl : Allowed V σ π c l) :
    (recordCarrier (termShape V σ d) (formulaShape V π d)).val.Evalb ![c.polynomialRecord l] := by
  rw [record_branches]
  have powerTerm := erasedPower (M := M) .term termErased
  have powerFormula := erasedPower (M := M) .formula formulaErased
  cases c with
  | variableName =>
    apply Or.inl
    refine ⟨_,rfl,(rawCarrier_sum_eval _ _ _ _ _).mpr (Or.inl ⟨l,rfl,hl⟩)⟩
  | functionSymbol k =>
    apply Or.inl
    exact ⟨_,rfl,(rawCarrier_sum_eval _ _ _ _ _).mpr
      (Or.inr ⟨_,rfl,(arityShape σ d _).mpr ⟨k,l,rfl,hl⟩⟩)⟩
  | quantifier =>
    apply Or.inr
    exact ⟨_,rfl,(rawCarrier_sum_eval _ _ _ _ _).mpr
      (Or.inr ⟨_,rfl,(rawCarrier_product_eval _ _ _ _ _).mpr
         ⟨l,0,rfl,hl,(formulaErased (0 : M)).mpr rfl⟩⟩)⟩
  | implication =>
    apply Or.inr
    exact ⟨_,rfl,(rawCarrier_sum_eval _ _ _ _ _).mpr (Or.inl ⟨_,rfl,
      (rawCarrier_sum_eval _ _ _ _ _).mpr (Or.inr ⟨_,rfl,(powerFormula 2 _).mpr pair_zeroes⟩)⟩)⟩
  | negation =>
    apply Or.inr
    exact ⟨_,rfl,(rawCarrier_sum_eval _ _ _ _ _).mpr (Or.inl ⟨_,rfl,
      (rawCarrier_sum_eval _ _ _ _ _).mpr (Or.inl ⟨_,rfl,
        (rawCarrier_sum_eval _ _ _ _ _).mpr (Or.inr ⟨_,rfl,(formulaErased _).mpr rfl⟩)⟩)⟩)⟩
  | equality =>
    apply Or.inr
    exact ⟨_,rfl,(rawCarrier_sum_eval _ _ _ _ _).mpr (Or.inl ⟨_,rfl,
      (rawCarrier_sum_eval _ _ _ _ _).mpr (Or.inl ⟨_,rfl,
        (rawCarrier_sum_eval _ _ _ _ _).mpr (Or.inl ⟨_,rfl,
          (rawCarrier_sum_eval _ _ _ _ _).mpr (Or.inl ⟨_,rfl,(powerTerm 2 _).mpr pair_zeroes⟩)⟩)⟩)⟩)⟩
  | relationSymbol k =>
    apply Or.inr
    exact ⟨_,rfl,(rawCarrier_sum_eval _ _ _ _ _).mpr (Or.inl ⟨_,rfl,
      (rawCarrier_sum_eval _ _ _ _ _).mpr (Or.inl ⟨_,rfl,
        (rawCarrier_sum_eval _ _ _ _ _).mpr (Or.inl ⟨_,rfl,
          (rawCarrier_sum_eval _ _ _ _ _).mpr
            (Or.inr ⟨_,rfl,(arityShape π d _).mpr ⟨k,l,rfl,hl⟩⟩)⟩)⟩)⟩)⟩

theorem recordCarrier_iff (r : M) :
    (recordCarrier (termShape V σ d) (formulaShape V π d)).val.Evalb ![r] ↔
      ∃ (c : Constructor d) (l : M), r = c.polynomialRecord l ∧ Allowed V σ π c l := by
  constructor
  · intro hr
    rcases (record_branches V σ π d r).mp hr with ⟨s,rfl,hs⟩ | ⟨s,rfl,hs⟩
    · rcases (rawCarrier_sum_eval _ _ _ _ _).mp hs with ⟨l,rfl,hl⟩ | ⟨f,rfl,hf⟩
      · exact ⟨.variableName,l,rfl,hl⟩
      · obtain ⟨k,l,rfl,hl⟩ := (arityShape σ d f).mp hf
        exact ⟨.functionSymbol k,l,rfl,hl⟩
    · rcases (rawCarrier_sum_eval _ _ _ _ _).mp hs with ⟨a,rfl,ha⟩ | ⟨u,rfl,hu⟩
      · rcases (rawCarrier_sum_eval _ _ _ _ _).mp ha with ⟨b,rfl,hb⟩ | ⟨u,rfl,hu⟩
        · rcases (rawCarrier_sum_eval _ _ _ _ _).mp hb with ⟨g,rfl,hg⟩ | ⟨u,rfl,hu⟩
          · rcases (rawCarrier_sum_eval _ _ _ _ _).mp hg with ⟨v,rfl,hv⟩ | ⟨v,rfl,hv⟩
            · obtain rfl := (erasedPower .term termErased 2 v).mp hv
              exact ⟨.equality,0,by simp [polynomialRecord],True.intro⟩
            · obtain ⟨k,l,rfl,hl⟩ := (arityShape π d v).mp hv
              exact ⟨.relationSymbol k,l,rfl,hl⟩
          · obtain rfl := (formulaErased u).mp hu
            exact ⟨.negation,0,rfl,True.intro⟩
        · obtain rfl := (erasedPower .formula formulaErased 2 u).mp hu
          exact ⟨.implication,0,by simp [polynomialRecord],True.intro⟩
      · obtain ⟨l,t,rfl,hl,ht⟩ := (rawCarrier_product_eval _ _ _ _ _).mp hu
        obtain rfl := (formulaErased t).mp ht
        exact ⟨.quantifier,l,rfl,hl⟩
  · rintro ⟨c,l,rfl,hl⟩
    exact polynomialRecord_allowed V σ π d c l hl

end CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords
