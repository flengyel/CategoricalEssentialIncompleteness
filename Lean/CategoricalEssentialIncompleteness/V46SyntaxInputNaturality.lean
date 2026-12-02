module

public import CategoricalEssentialIncompleteness.V46SyntaxSortComparison
public import CategoricalEssentialIncompleteness.V46NativeSyntaxInputMaps

/-! # The natural comparison of the two syntax endofunctors -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable (V : D) (σ π : ℕ → D) {Q S : Over (sorts D)} (h : Q ⟶ S) {d : ℕ}

theorem monomialIso_natural (t : Constructor d) :
    constructorMap h V σ π t ≫ (monomialIso V σ π S t).hom =
      (monomialIso V σ π Q t).hom ≫ nativeMap (sortPairMap h) σ V π t := by
  cases t with
  | «variable» =>
    change prod.map (𝟙 V) (𝟙 _) ≫ prod.fst = prod.fst ≫ 𝟙 V
    simp
  | function n =>
    change prod.map (𝟙 _) (finitePowerMap (fiberMap h .term) n) ≫ prod.map (𝟙 _) (termPowerIso (sortPair S) n).hom =
      prod.map (𝟙 _) (termPowerIso (sortPair Q) n).hom ≫ prod.map (𝟙 _) (termPowerMap (sortPairMap h) n)
    rw [prod.map_map, prod.map_map]
    exact congrArg (prod.map (𝟙 _ ≫ 𝟙 _) ·) (termPowerMap_natural (sortPairMap h) n)
  | relation n =>
    change prod.map (𝟙 _) (finitePowerMap (fiberMap h .term) n) ≫ prod.map (𝟙 _) (termPowerIso (sortPair S) n).hom =
      prod.map (𝟙 _) (termPowerIso (sortPair Q) n).hom ≫ prod.map (𝟙 _) (termPowerMap (sortPairMap h) n)
    rw [prod.map_map, prod.map_map]
    exact congrArg (prod.map (𝟙 _ ≫ 𝟙 _) ·) (termPowerMap_natural (sortPairMap h) n)
  | equality =>
    change prod.map (𝟙 _) (prod.map (fiberMap h .term) (fiberMap h .term)) ≫ prod.snd = prod.snd ≫ _
    exact prod.map_snd _ _
  | negation =>
    change prod.map (𝟙 _) (fiberMap h .formula) ≫ prod.snd = prod.snd ≫ _
    exact prod.map_snd _ _
  | implication =>
    change prod.map (𝟙 _) (prod.map (fiberMap h .formula) (fiberMap h .formula)) ≫ prod.snd = prod.snd ≫ _
    exact prod.map_snd _ _
  | quantification =>
    change prod.map (𝟙 V) (fiberMap h .formula) ≫ 𝟙 _ = 𝟙 _ ≫ prod.map (𝟙 V) (fiberMap h .formula)
    simp

theorem combinedIso_natural (d : ℕ) :
    ((rules V σ π d).inference.map h).left ≫ (combinedIso V σ π S d).hom =
      (combinedIso V σ π Q d).hom ≫ allInputMap (sortPairMap h) σ V π d := by
  apply ruleConstructor_ext
  intro t
  rw [ruleConstructor_map_assoc, ruleConstructor_iso, ruleConstructor_iso_assoc, nativeConstructor_map,
    ← Category.assoc, monomialIso_natural, Category.assoc]

abbrev polynomial (d : ℕ) :=
  SyntaxPolynomial.jointFunctor (SyntaxPolynomial.termExpression V σ d) (SyntaxPolynomial.formulaExpression V π d)

theorem overIso_natural (d : ℕ) :
    (rules V σ π d).inference.map h ≫ (overIso V σ π S d).hom =
      (overIso V σ π Q d).hom ≫ glueFunctor.map ((polynomial V σ π d).map (sortPairMap h)) := by
  apply Over.OverMorphism.ext
  exact combinedIso_natural V σ π h d

/-- The polynomial for the two syntax sorts is the finite-rule endofunctor
under the equivalence between sort-indexed families and pairs. -/
def polynomialIso (d : ℕ) : (rules V σ π d).inference ⋙ categoryEquivalence.functor ≅
    categoryEquivalence.functor ⋙ polynomial V σ π d :=
  NatIso.ofComponents (fun A =>
    categoryEquivalence.functor.mapIso (overIso V σ π A d) ≪≫ splitGlue (syntaxPair V σ π (sortPair A) d)) (by
    intro A B f
    change categoryEquivalence.functor.map ((rules V σ π d).inference.map f) ≫
        categoryEquivalence.functor.map (overIso V σ π B d).hom ≫ (splitGlue _).hom =
      (categoryEquivalence.functor.map (overIso V σ π A d).hom ≫ (splitGlue _).hom) ≫ (polynomial V σ π d).map (sortPairMap f)
    rw [← Category.assoc, ← Functor.map_comp, overIso_natural, Functor.map_comp, Category.assoc, splitGlue_natural, Category.assoc])

end CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
