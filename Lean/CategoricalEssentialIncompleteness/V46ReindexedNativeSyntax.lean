module

public import CategoricalEssentialIncompleteness.V46NativePolynomialReindexing

/-! # Initiality of the reindexed native syntax algebra -/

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

def nativeImageAlgebra (A : Endofunctor.Algebra (polynomial V σ π d)) :
    Endofunctor.Algebra (polynomial v₀ (σ₀) (π₀) d) :=
  ExpressionImage.algebra K (ExpressionImage.terms K V σ d) (ExpressionImage.formulas K V π d) A

def nativeImageIso : nativeImageAlgebra K V σ π (B) ≅ (B₀) := by
  refine Endofunctor.Algebra.isoMk (e) (Prod.ext ?_ ?_)
  · let i := ExpressionImage.terms K V σ d
    let c := ExpressionImage.evalIso K (Iso.refl ((K.prod K).obj (sortPair A.a))) i
    change _ ≫ (B₀).str.1 = (c.inv ≫ K.map (B).str.1) ≫ (mappedFiberIso K A.a .term).hom
    apply (cancel_epi c.hom).mp
    have h := ExpressionImage.evalIso_hom K (e) i
    have hc := h.trans (congrArg Iso.hom (termExpressionImage K (e) V σ d))
    calc
      _ = (termInputImage K (e) σ V d).hom ≫ (B₀).str.1 := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (B₀).str.1) hc)
      _ = _ := (imageStructure_term K V σ π A).trans (by simp only [Category.assoc, Iso.hom_inv_id_assoc])
  · let i := ExpressionImage.formulas K V π d
    let c := ExpressionImage.evalIso K (Iso.refl ((K.prod K).obj (sortPair A.a))) i
    change _ ≫ (B₀).str.2 = (c.inv ≫ K.map (B).str.2) ≫ (mappedFiberIso K A.a .formula).hom
    apply (cancel_epi c.hom).mp
    have h := ExpressionImage.evalIso_hom K (e) i
    have hc := h.trans (congrArg Iso.hom (formulaExpressionImage K (e) V π d))
    calc
      _ = (formulaInputImage K (e) V π d).hom ≫ (B₀).str.2 := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (B₀).str.2) hc)
      _ = _ := (imageStructure_formula K V σ π A).trans (by simp only [Category.assoc, Iso.hom_inv_id_assoc])

variable {L : (X : C) → StableListAlgebra X} {M : (Y : D) → StableListAlgebra Y}

def nativeSyntaxImageInitial (preserves : PreservesListAlgebras K L M) :
    IsInitial (nativeImageAlgebra K V σ π (syntaxAlgebra L V σ π d)) := by
  let A := RuleStackPaths.algebra L (rules V σ π d)
  let h := AlgebraTransport.initial categoryEquivalence (polynomialIso v₀ (σ₀) (π₀) d) _
    (imageInitial K V σ π preserves A (RuleStackPaths.initial L _))
  exact h.ofIso (nativeImageIso K V σ π A).symm

end CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
