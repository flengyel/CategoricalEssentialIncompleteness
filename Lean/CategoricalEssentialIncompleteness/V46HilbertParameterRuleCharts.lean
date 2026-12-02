/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46HilbertParameterRules
public import CategoricalEssentialIncompleteness.V46FirstOrderRuleTransport
public import CategoricalEssentialIncompleteness.V46SliceBaseChangeGeometry
public import CategoricalEssentialIncompleteness.V46SliceRuleObjects

/-! # The chosen unary, binary and nullary Hilbert coefficient objects

The chosen product of two constant families in a parameter slice is canonically
isomorphic to the constant family of their product. The nullary coefficient
uses the coproduct of the logical family and the given axiom subobject. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.HilbertParameterRules
open ArithmeticIndexedFibers
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {V F L S : D} (logical : L ⟶ F) (sentence : S ⟶ F) (all : V ⨯ F ⟶ F) (imp : F ⨯ F ⟶ F)
variable (P : D) (A : Subobject (P ⨯ S))
local instance : Regular (Over P) := RegularSlices.regular P
local instance : FinitaryExtensive (Over P) := RegularSlices.finitaryExtensive P
local instance : PreservesFiniteLimits (constantFamilyFunctor P) :=
  SliceBaseChangeGeometry.constant_preservesFiniteLimits P
local notation "G" => constantFamilyFunctor P

abbrev axiomFamily : Over P := Over.mk (A.arrow ≫ (prod.fst : P ⨯ S ⟶ P))

abbrev axiomMap : axiomFamily P A ⟶ (G).obj S := Over.homMk A.arrow rfl

abbrev sliceRules := firstOrderRules ((G).map logical) ((G).map sentence) (axiomMap P A)
  (FirstOrderRuleTransport.mappedAll (G) all) (FirstOrderRuleTransport.mappedImp (G) imp)

abbrev chosenRules : RulePresentation (P ⨯ F) 2 :=
  SliceRuleObjects.rules (sliceRules logical sentence all imp P A)

local notation "B" => family logical sentence all imp P A
local notation "R" => chosenRules logical sentence all imp P A

def coefficientIso : ∀ i : Fin 3, (B).instances i ≅ (R).instances i :=
  Fin.cases (asIso (coprodComparison (Over.forget P) ((G).obj L) (axiomFamily P A)))
    (Fin.cases ((Over.forget P).mapIso (asIso (prodComparison (G) V F)))
      (Fin.cases ((Over.forget P).mapIso (asIso (prodComparison (G) F F))) (fun i => i.elim0)))

omit [FinitaryExtensive D] in
private theorem product_fst (X Y : D) :
    (prodComparison (G) X Y).left ≫ (prod.fst : (G).obj X ⨯ (G).obj Y ⟶ _).left =
      prod.map (𝟙 P) (prod.fst : X ⨯ Y ⟶ X) :=
  congrArg Over.Hom.left (prodComparison_fst (G) X Y)

omit [FinitaryExtensive D] in
private theorem product_snd (X Y : D) :
    (prodComparison (G) X Y).left ≫ (prod.snd : (G).obj X ⨯ (G).obj Y ⟶ _).left =
      prod.map (𝟙 P) (prod.snd : X ⨯ Y ⟶ Y) :=
  congrArg Over.Hom.left (prodComparison_snd (G) X Y)

omit [FinitaryExtensive D] in
private theorem product_operation {X Y Z : D} (f : X ⨯ Y ⟶ Z) :
    (prodComparison (G) X Y).left ≫ (inv (prodComparison (G) X Y) ≫ (G).map f).left =
      prod.map (𝟙 P) f := by
  change ((prodComparison (G) X Y) ≫ inv (prodComparison (G) X Y) ≫ (G).map f).left = _
  rw [IsIso.hom_inv_id_assoc]
  rfl

theorem coefficientConclusion (i : Fin 3) :
    (coefficientIso logical sentence all imp P A i).hom ≫ (R).conclusion i = (B).conclusion i := by
  fin_cases i
  · change coprodComparison (Over.forget P) ((G).obj L) (axiomFamily P A) ≫
        (coprod.desc ((G).map logical) (axiomMap P A ≫ (G).map sentence)).left =
      coprod.desc (prod.map (𝟙 P) logical) (A.arrow ≫ prod.map (𝟙 P) sentence)
    apply coprod.hom_ext
    · rw [coprodComparison_inl_assoc,coprod.inl_desc]
      exact congrArg Over.Hom.left (coprod.inl_desc _ _)
    · rw [coprodComparison_inr_assoc,coprod.inr_desc]
      exact congrArg Over.Hom.left (coprod.inr_desc _ _)
  · exact product_operation P all
  · exact product_snd P F F

theorem coefficientPremises (i : Fin 3) :
    (coefficientIso logical sentence all imp P A i).hom ≫ (R).premises i = (B).premises i := by
  fin_cases i
  · exact terminal.hom_ext _ _
  · change (prodComparison (G) V F).left ≫
        (prod.snd : (G).obj V ⨯ (G).obj F ⟶ _).left ≫ 𝟙 _ =
      prod.lift prod.fst (prod.snd ≫ prod.snd)
    rw [Category.comp_id,product_snd]
    apply prod.hom_ext <;> simp
  · change (prodComparison (G) F F).left ≫
        (prod.lift (prod.fst : (G).obj F ⨯ (G).obj F ⟶ _) (FirstOrderRuleTransport.mappedImp (G) imp)).left ≫
          prod.lift ((prod.fst : (G).obj F ⨯ (G).obj F ⟶ _).left ≫ 𝟙 _)
            (prod.snd : (G).obj F ⨯ (G).obj F ⟶ _).left =
      prod.lift (prod.lift prod.fst (prod.snd ≫ prod.fst)) (prod.lift prod.fst (prod.snd ≫ imp))
    let k := prod.lift (prod.fst : (G).obj F ⨯ (G).obj F ⟶ _) (FirstOrderRuleTransport.mappedImp (G) imp)
    have hf : k.left ≫ (prod.fst : (G).obj F ⨯ (G).obj F ⟶ _).left = _ :=
      congrArg Over.Hom.left (prod.lift_fst _ _)
    have hs : k.left ≫ (prod.snd : (G).obj F ⨯ (G).obj F ⟶ _).left = _ :=
      congrArg Over.Hom.left (prod.lift_snd _ _)
    apply prod.hom_ext
    · simp only [Category.comp_id,Category.assoc,prod.lift_fst]
      change (prodComparison (G) F F).left ≫ k.left ≫ _ = _
      rw [hf,product_fst]
      erw [prod.lift_fst]
      apply prod.hom_ext <;> simp
    · simp only [Category.assoc,prod.lift_snd]
      change (prodComparison (G) F F).left ≫ k.left ≫ _ = _
      rw [hs]
      change (prodComparison (G) F F).left ≫ (inv (prodComparison (G) F F) ≫ (G).map imp).left = _
      rw [product_operation]
      erw [prod.lift_snd]
      apply prod.hom_ext <;> simp

end CategoricalEssentialIncompleteness.V46.HilbertParameterRules
