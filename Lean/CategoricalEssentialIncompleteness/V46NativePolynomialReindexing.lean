module

public import CategoricalEssentialIncompleteness.V46PolynomialImageExpressions
public import CategoricalEssentialIncompleteness.V46SyntaxImageStructure

/-! # Images of the native term and formula polynomials -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v v' u u'
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
open FiniteRuleTransport
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
variable [Regular C] [FinitaryExtensive C] [Regular D] [FinitaryExtensive D]
variable (K : C ⥤ D) [PreservesFiniteLimits K] [PreservesFiniteCoproducts K]
variable {X : C × C} {Y : D × D} (e : (K.prod K).obj X ≅ Y)

omit [PreservesFiniteCoproducts K] in
theorem termPowerImage_succ (n : ℕ) :
    (termPowerImageIso K e (n+2)).hom = (productImageIso K (termPowerImageIso K e (n+1)) (termSortIso K e)).hom := by
  change K.map (prod.map (termPowerIso X (n+1)).inv (𝟙 _)) ≫
    (prodComparison K _ _ ≫ prod.map (powerIso K X.1 (n+1)).hom (𝟙 _)) ≫
    prod.map (finitePowerMap (termSortIso K e).hom (n+1)) (termSortIso K e).hom ≫
    prod.map (termPowerIso Y (n+1)).hom (𝟙 _) = _
  simp only [productImageIso, Iso.trans_hom, prod.mapIso_hom, asIso_hom, termPowerImageIso, Functor.mapIso_inv,
    Iso.symm_hom, ForwardRuleRelabelling.powerIsoOfIso, Category.assoc, prodComparison_natural_assoc,
    prod.map_map, K.map_id, Category.id_comp, Category.comp_id]

theorem termPowerImage (n : ℕ) :
    ExpressionImage.evalIso K e (ExpressionImage.power K (.term : ExpressionImage K .term .term) n) =
      termPowerImageIso K e n := by
  induction n with
  | zero =>
    apply Iso.ext
    exact (terminalIsTerminal.hom_ext _ _)
  | succ n ih =>
    cases n with
    | zero =>
      apply Iso.ext
      simp [termPowerImageIso, termPowerIso, powerIso, ForwardRuleRelabelling.powerIsoOfIso, finitePowerMap,
        ExpressionImage.evalIso, ExpressionImage.power]
      exact (Category.id_comp _).symm
    | succ n =>
      apply Iso.ext
      change (productImageIso K _ _).hom = _
      rw [termPowerImage_succ, ih]
      rfl

theorem symbolSumsImage (σ : ℕ → C) (d : ℕ) :
    ExpressionImage.evalIso K e (ExpressionImage.symbols K σ d) = symbolSumImageIso K e σ d := by
  induction d with
  | zero =>
    change productImageIso K (Iso.refl _) _ = productImageIso K (Iso.refl _) _
    rw [termPowerImage]
  | succ d ih =>
    change sumImageIso K _ (productImageIso K (Iso.refl _) _) = sumImageIso K _ (productImageIso K (Iso.refl _) _)
    rw [ih, termPowerImage]

theorem termExpressionImage (V : C) (σ : ℕ → C) (d : ℕ) :
    ExpressionImage.evalIso K e (ExpressionImage.terms K V σ d) = termInputImage K e σ V d := by
  change sumImageIso K (Iso.refl _) _ = sumImageIso K (Iso.refl _) _
  rw [symbolSumsImage]

theorem formulaExpressionImage (V : C) (π : ℕ → C) (d : ℕ) :
    ExpressionImage.evalIso K e (ExpressionImage.formulas K V π d) = formulaInputImage K e V π d := by
  simp only [ExpressionImage.formulas, ExpressionImage.power, ExpressionImage.evalIso, formulaInputImage, symbolSumsImage]

end CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
