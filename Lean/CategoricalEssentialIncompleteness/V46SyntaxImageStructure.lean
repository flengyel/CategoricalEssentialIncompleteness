module

public import CategoricalEssentialIncompleteness.V46SyntaxAssembledAlgebra

/-! # Change of base for the two native syntax structure morphisms -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v v' u u'
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
variable [Regular C] [FinitaryExtensive C] [Regular D] [FinitaryExtensive D]
variable (K : C ⥤ D) [PreservesFiniteLimits K] [PreservesFiniteCoproducts K]
variable (V : C) (σ π : ℕ → C) {d : ℕ}
local notation "v₀" => K.obj V
local notation "σ₀" => fun n => K.obj (σ n)
local notation "π₀" => fun n => K.obj (π n)
variable (A : Endofunctor.Algebra (rules V σ π d).inference)
local notation "B" => syntaxOfRules V σ π d A
local notation "A₀" => imageAlgebra K V σ π A
local notation "B₀" => syntaxOfRules v₀ (σ₀) (π₀) d (A₀)
local notation "e" => mappedSortPair K A.a
local notation "Q₀" => mappedFamily K A.a

theorem imageStructure :
    (allInputsImage K (e) σ V π d).hom ≫ coprod.map (B₀).str.1 (B₀).str.2 ≫ (assembly (Q₀)).hom =
      K.map (coprod.map (B).str.1 (B).str.2 ≫ (assembly A.a).hom) := by
  apply (cancel_epi (K.map (combinedIso V σ π A.a d).hom)).mp
  rw [← Category.assoc, combinedIso_image, Category.assoc]
  exact (congrArg ((mappedAllInputsIso K V σ π A.a d).hom ≫ ·) (assembledStructure v₀ (σ₀) (π₀) d (A₀))).trans
    ((mappedAllInputs_structure K V σ π A).trans (((congrArg K.map (assembledStructure V σ π d A)).symm).trans (K.map_comp _ _)))

theorem imageStructure_term :
    (termInputImage K (e) σ V d).hom ≫ (B₀).str.1 = K.map (B).str.1 ≫ (mappedFiberIso K A.a .term).hom := by
  have h := congrArg (K.map coprod.inl ≫ ·) (imageStructure K V σ π A)
  change K.map coprod.inl ≫ (sumImageIso K _ _).hom ≫ coprod.map _ _ ≫ (assembly (Q₀)).hom = _ at h
  rw [sumImage_left_assoc, coprod.inl_map_assoc, assembly_left, ← K.map_comp,
    coprod.inl_map_assoc, assembly_left, K.map_comp] at h
  have : Mono (fiberInclusion (Q₀) .term) := inferInstanceAs (Mono (pullback.fst _ coprod.inl))
  apply (cancel_mono (fiberInclusion (Q₀) .term)).mp
  rw [Category.assoc, Category.assoc, mappedFiber_inclusion]
  exact h

theorem imageStructure_formula :
    (formulaInputImage K (e) V π d).hom ≫ (B₀).str.2 = K.map (B).str.2 ≫ (mappedFiberIso K A.a .formula).hom := by
  have h := congrArg (K.map coprod.inr ≫ ·) (imageStructure K V σ π A)
  change K.map coprod.inr ≫ (sumImageIso K _ _).hom ≫ coprod.map _ _ ≫ (assembly (Q₀)).hom = _ at h
  rw [sumImage_right_assoc, coprod.inr_map_assoc, assembly_right, ← K.map_comp,
    coprod.inr_map_assoc, assembly_right, K.map_comp] at h
  have : Mono (fiberInclusion (Q₀) .formula) := inferInstanceAs (Mono (pullback.fst _ coprod.inr))
  apply (cancel_mono (fiberInclusion (Q₀) .formula)).mp
  rw [Category.assoc, Category.assoc, mappedFiber_inclusion]
  exact h

end CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
