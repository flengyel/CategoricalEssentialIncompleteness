/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module
public import CategoricalEssentialIncompleteness.V46HilbertParameterRuleCharts
public import CategoricalEssentialIncompleteness.V46CartesianRuleAlgebra

/-! # Ordered constructors of the pulled-back Hilbert derivation algebra

The comparison uses the chosen coefficient objects in the two parameter slices.
The morphism to a tree over the original parameter takes a constructor to the
same constructor with the transported label and ordered children. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.HilbertParameterRules
open ArithmeticIndexedFibers
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {P Q V F L S : D}
variable (logical : L ⟶ F) (sentence : S ⟶ F) (all : V ⨯ F ⟶ F) (imp : F ⨯ F ⟶ F)
variable (g : Q ⟶ P) (A : Subobject (P ⨯ S))
local notation "R" => chosenRules logical sentence all imp P A
local notation "R'" => chosenRules logical sentence all imp Q (pulledAxioms g A)
local notation "eP" => coefficientIso logical sentence all imp P A
local notation "eQ" => coefficientIso logical sentence all imp Q (pulledAxioms g A)

def chosenLabel (i : Fin 3) : (R').instances i ⟶ (R).instances i :=
  (eQ i).inv ≫ label logical sentence all imp g A i ≫ (eP i).hom

theorem chosenConclusionSquare (i : Fin 3) : IsPullback (chosenLabel logical sentence all imp g A i)
    ((R').conclusion i) ((R).conclusion i) (prod.map g (𝟙 F)) := by
  apply (conclusionSquare logical sentence all imp g A i).of_iso (eQ i) (eP i) (Iso.refl _) (Iso.refl _)
  · simp [chosenLabel]
  · simpa only [Iso.refl_hom, Category.comp_id] using (coefficientConclusion logical sentence all imp Q (pulledAxioms g A) i).symm
  · simpa only [Iso.refl_hom, Category.comp_id] using (coefficientConclusion logical sentence all imp P A i).symm
  · simp

def chosenChange : RuleBaseChange.Data (prod.map g (𝟙 F)) R' R where
  instanceMap := chosenLabel logical sentence all imp g A
  conclusion := chosenConclusionSquare logical sentence all imp g A
  premises i := by
    rw [← cancel_epi (eQ i).hom, ← Category.assoc, coefficientPremises]
    simp only [chosenLabel, Category.assoc, Iso.hom_inv_id_assoc, coefficientPremises]
    exact (change logical sentence all imp g A).premises i

abbrev chosenTranslation : RulePresentation.Translation R' R :=
  (chosenChange logical sentence all imp g A).translation

def chosenComparison : (R).inference ⋙ Over.pullback (prod.map g (𝟙 F)) ≅
    Over.pullback (prod.map g (𝟙 F)) ⋙ (R').inference :=
  RuleBaseChange.comparison _ _ _ (chosenChange logical sentence all imp g A)

end CategoricalEssentialIncompleteness.V46.HilbertParameterRules
