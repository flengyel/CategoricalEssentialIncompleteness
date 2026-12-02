module

public import CategoricalEssentialIncompleteness.V46SyntaxPolynomialImages

/-! # The two descriptions of every reindexed constructor agree -/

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
variable (V : C) (σ π : ℕ → C) {d : ℕ} (Q : Over (sorts C))
local notation "v₀" => K.obj V
local notation "σ₀" => fun n => K.obj (σ n)
local notation "π₀" => fun n => K.obj (π n)
local notation "Q₀" => mappedFamily K Q
local notation "e" => mappedSortPair K Q

theorem rawMonomial_fst (t : Constructor d) :
    (rawMonomialIso K V σ π Q t).hom ≫ prod.fst = K.map prod.fst ≫ (coefficientIso K V σ π t).hom := by
  simp only [rawMonomialIso, Iso.trans_hom, asIso_hom, prod.mapIso_hom, Category.assoc,
    prod.map_fst, prodComparison_fst_assoc]

theorem rawMonomial_snd (t : Constructor d) :
    (rawMonomialIso K V σ π Q t).hom ≫ prod.snd = K.map prod.snd ≫ (fiberTupleIso K Q t.input t.arity).hom := by
  simp only [rawMonomialIso, Iso.trans_hom, asIso_hom, prod.mapIso_hom, Category.assoc,
    prod.map_snd, prodComparison_snd_assoc]

theorem tuple_two (s : SortName) :
    (fiberTupleIso K Q s 2).hom = (productImageIso K (mappedFiberIso K Q s) (mappedFiberIso K Q s)).hom := by
  change (powerIso K _ 2).hom ≫ finitePowerMap _ 2 = _
  rw [powerIso_two]
  rfl

theorem tuple_one (s : SortName) : (fiberTupleIso K Q s 1).hom = (mappedFiberIso K Q s).hom := by
  change 𝟙 _ ≫ (mappedFiberIso K Q s).hom = _
  exact Category.id_comp _

theorem monomialIso_image (t : Constructor d) :
    K.map (monomialIso V σ π Q t).hom ≫ (nativeMonomialImage K (e) σ V π t).hom =
      (rawMonomialIso K V σ π Q t).hom ≫ (monomialIso v₀ (σ₀) (π₀) (Q₀) t).hom := by
  cases t with
  | «variable» => exact (rawMonomial_fst K V σ π Q .variable).symm
  | equality =>
    exact (congrArg (K.map prod.snd ≫ ·) (tuple_two K Q .term).symm).trans (rawMonomial_snd K V σ π Q .equality).symm
  | negation =>
    exact (congrArg (K.map prod.snd ≫ ·) (tuple_one K Q .formula).symm).trans (rawMonomial_snd K V σ π Q .negation).symm
  | implication =>
    exact (congrArg (K.map prod.snd ≫ ·) (tuple_two K Q .formula).symm).trans (rawMonomial_snd K V σ π Q .implication).symm
  | quantification =>
    change K.map (𝟙 _) ≫ (productImageIso K (Iso.refl _) (mappedFiberIso K Q .formula)).hom =
      (prodComparison K _ _ ≫ prod.map (𝟙 _) (fiberTupleIso K Q .formula 1).hom) ≫ 𝟙 _
    rw [K.map_id, Category.id_comp, Category.comp_id, tuple_one]
    rfl
  | function n =>
    simp [monomialIso, nativeMonomialImage, rawMonomialIso, symbolImageIso, productImageIso, termPowerImageIso,
      fiberTupleIso, ForwardRuleRelabelling.powerIsoOfIso, prodComparison_natural_assoc, coefficientIso,
      prod.map_map, ← K.map_comp_assoc]
    rfl
  | relation n =>
    simp [monomialIso, nativeMonomialImage, rawMonomialIso, symbolImageIso, productImageIso, termPowerImageIso,
      fiberTupleIso, ForwardRuleRelabelling.powerIsoOfIso, prodComparison_natural_assoc, coefficientIso,
      prod.map_map, ← K.map_comp_assoc]
    rfl

theorem mappedConstructors_ext {Y : D} (f g : K.obj (((rules V σ π d).inference.obj Q).left) ⟶ Y)
    (ht : ∀ t : Constructor d, K.map (ruleConstructor V σ π Q t) ≫ f = K.map (ruleConstructor V σ π Q t) ≫ g) : f = g := by
  apply (cancel_epi (mappedAllInputsIso K V σ π Q d).inv).mp
  apply ruleConstructor_ext
  intro t
  apply (cancel_epi (rawMonomialIso K V σ π Q t).hom).mp
  have cut (u : K.obj (((rules V σ π d).inference.obj Q).left) ⟶ Y) :
      (rawMonomialIso K V σ π Q t).hom ≫ ruleConstructor v₀ (σ₀) (π₀) (Q₀) t ≫
          (mappedAllInputsIso K V σ π Q d).inv ≫ u = K.map (ruleConstructor V σ π Q t) ≫ u := by
    rw [← mappedRuleConstructor_assoc, Iso.hom_inv_id_assoc]
  exact (cut f).trans ((ht t).trans (cut g).symm)

theorem combinedIso_image (d : ℕ) :
    K.map (combinedIso V σ π Q d).hom ≫ (allInputsImage K (e) σ V π d).hom =
      (mappedAllInputsIso K V σ π Q d).hom ≫ (combinedIso v₀ (σ₀) (π₀) (Q₀) d).hom := by
  apply mappedConstructors_ext K V σ π Q
  intro t
  rw [← K.map_comp_assoc, ruleConstructor_iso, K.map_comp, Category.assoc, nativeConstructor_image,
    mappedRuleConstructor_assoc, ruleConstructor_iso, ← Category.assoc, monomialIso_image, Category.assoc]

end CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
