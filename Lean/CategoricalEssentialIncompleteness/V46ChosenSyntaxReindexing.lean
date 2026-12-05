module

public import CategoricalEssentialIncompleteness.V46SyntaxFromParameterizedLists

/-! # Reindexing any chosen initial algebra for the finite syntax signature -/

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
namespace ExpressionImage

theorem naturality {p q} (i : ExpressionImage K p q) {X Y : C × C} (f : X ⟶ Y) :
    K.map (p.eval.map f) ≫ (evalIso K (Iso.refl ((K.prod K).obj Y)) i).hom =
      (evalIso K (Iso.refl ((K.prod K).obj X)) i).hom ≫ q.eval.map ((K.prod K).map f) := by
  induction i with
  | term | formula => exact (Category.comp_id _).trans (Category.id_comp _).symm
  | coefficient A => change K.map (𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _; rw [K.map_id]
  | unit => exact terminalIsTerminal.hom_ext _ _
  | product i j hi hj =>
    change K.map (prod.map _ _) ≫ prodComparison K _ _ ≫ prod.map _ _ =
      (prodComparison K _ _ ≫ prod.map _ _) ≫ prod.map _ _
    rw [prodComparison_natural_assoc, prod.map_map, Category.assoc, prod.map_map, hi, hj]
  | sum i j hi hj =>
    change K.map (coprod.map _ _) ≫ inv (coprodComparison K _ _) ≫ coprod.map _ _ =
      (inv (coprodComparison K _ _) ≫ coprod.map _ _) ≫ coprod.map _ _
    apply (cancel_epi (coprodComparison K _ _)).mp
    rw [← Category.assoc, coprodComparison_natural]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc, coprod.map_map, hi, hj]

theorem isoStructure {p q} (i : ExpressionImage K p q) {X Y : C × C} {f : X ⟶ Y} {B T : C}
    {β : p.eval.obj Y ⟶ T} {α : p.eval.obj X ⟶ B} {g : B ⟶ T} (h : p.eval.map f ≫ β = α ≫ g) :
    q.eval.map ((K.prod K).map f) ≫ (evalIso K (Iso.refl ((K.prod K).obj Y)) i).inv ≫ K.map β =
    ((evalIso K (Iso.refl ((K.prod K).obj X)) i).inv ≫ K.map α) ≫ K.map g := by
  apply (cancel_epi (evalIso K (Iso.refl ((K.prod K).obj X)) i).hom).mp
  rw [← Category.assoc, ← naturality, Category.assoc, Iso.hom_inv_id_assoc,
    Category.assoc, Iso.hom_inv_id_assoc, ← K.map_comp, ← K.map_comp, h]

def isoOfIso {p q p' q'} (i : ExpressionImage K p p') (j : ExpressionImage K q q')
    {A B : Endofunctor.Algebra (SyntaxPolynomial.jointFunctor p q)} (e : A ≅ B) : algebra K i j A ≅ algebra K i j B := by
  refine Endofunctor.Algebra.isoMk ((K.prod K).mapIso ((Endofunctor.Algebra.forget _).mapIso e)) (Prod.ext ?_ ?_)
  · exact isoStructure K i (congrArg Prod.fst e.hom.h)
  · exact isoStructure K j (congrArg Prod.snd e.hom.h)
end ExpressionImage

variable {L : (X : C) → StableListAlgebra X} {M : (Y : D) → StableListAlgebra Y}

def chosenImageInitial (h : PreservesListAlgebras K L M) (V : C) (σ π : ℕ → C) (d : ℕ)
    (A : Endofunctor.Algebra (polynomial V σ π d)) (hi : IsInitial A) : IsInitial (nativeImageAlgebra K V σ π A) :=
  (nativeSyntaxImageInitial K V σ π h).ofIso (ExpressionImage.isoOfIso K (ExpressionImage.terms K V σ d)
    (ExpressionImage.formulas K V π d) ((syntaxInitial L V σ π d).uniqueUpToIso hi))

local instance (P : C) : Regular (Over P) := RegularSlices.regular P
local instance (P : C) : FinitaryExtensive (Over P) := RegularSlices.finitaryExtensive P
attribute [local instance] SequentialReindexing.pullbackPreservesFiniteCoproducts

def chosenPullbackInitial (lists : (X : C) → StableListAlgebra X) {P Q : C} (g : Q ⟶ P)
    (V : Over P) (σ π : ℕ → Over P) (d : ℕ) (B : Endofunctor.Algebra (polynomial V σ π d)) (hi : IsInitial B) :
    IsInitial (nativeImageAlgebra (Over.pullback g) V σ π B) :=
  chosenImageInitial (Over.pullback g) (PreservesListAlgebras.pullback lists g) V σ π d B hi

end CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
