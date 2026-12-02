/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module
public import CategoricalEssentialIncompleteness.V46MillerParameterizedDeduction
public import CategoricalEssentialIncompleteness.V46EffectiveRuleRanks
public import CategoricalEssentialIncompleteness.V46FiniteRulePullbackRanks
public import CategoricalEssentialIncompleteness.V46ParameterDerivationComparison
public import CategoricalEssentialIncompleteness.V46HilbertParameterChange

/-! # Change of parameter in the Miller derivation algebra

Lemma 9.6 permits an arbitrary axiom subobject and an arbitrary morphism of
parameters. The algebra comparison is an isomorphism because every finite
tree has a unique inverse image over the new parameter and conclusion. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.Miller.ParameterizedDeduction
open FiniteRuleRanks ArithmeticIndexedFibers.RuleBaseChange
variable (z : Point)
local notation "Ω" => Uniform.Family.ofPoint z
local notation "E" => Total.pointPresentation z
local notation "J₀" => Syntax.numericalFunctor (Ω)
local notation "J" => (Syntax.numericalFunctor (Uniform.Family.ofPoint z) ⋙ Equivalence.functor (Total.pointPresentation z))
local notation "K" => (Equivalence.inverse (Total.pointPresentation z) ⋙ Total.underlying)

local instance numericalLimits : PreservesFiniteLimits (J₀) := by
  let : PreservesFiniteLimits ((J₀) ⋙ Total.underlying) :=
    preservesFiniteLimits_of_natIso (Syntax.numericalComparison (Ω)).symm
  exact preservesFiniteLimits_of_reflects_of_preserves (J₀) Total.underlying

def numericalRankChart : (J) ⋙ (K) ≅ NumericalUnderlying.functor :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (J₀) ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (E).unitIso.symm Total.underlying ≪≫ Functor.leftUnitor _) ≪≫
    Syntax.numericalComparison (Ω)

section Comparison
variable {F F' : Total.CanonicalTotal z} {j : F' ⟶ F}
variable {R' : RulePresentation F' 2} {R : RulePresentation F 2}
variable (d : Data j R' R) (B' : Endofunctor.Algebra R'.inference) (hB' : IsInitial B')
variable (B : Endofunctor.Algebra R.inference) (hB : IsInitial B)
include hB in
theorem treeComparison_isIso : IsIso (d.treeComparison B' hB' B) := by
  let : PreservesFiniteCoproducts (Total.underlying (P := (Ω))) := ⟨fun _ => inferInstance⟩
  let O := FiniteRuleRanks.numerical.map (J)
  let v := FiniteRuleRanks.Interpretation.map FiniteRuleRanks.numerical (J) (K)
    (numericalRankChart z) numericalInterpretation
  have h := comparison_bijective d B O hB (K) v B' hB'
  have : IsIso ((K).map (d.treeComparison B' hB' B).f.left) := (isIso_iff_bijective _).mpr h
  exact d.isIso_treeComparison B' hB' B (isIso_of_reflects_iso _ (K))
end Comparison

section Signature
variable {V : Total.CanonicalTotal z} {σ π : ℕ → Total.CanonicalTotal z} {n : ℕ}
variable (S : CategoricalSyntax V σ π n) {P Q : Total.CanonicalTotal z} (g : Q ⟶ P)
variable (A : Subobject (P ⨯ S.sentenceObject))
abbrev changeOfParameter : Data (prod.map g (𝟙 S.algebra.a.2))
    (printedRules z S Q (HilbertParameterRules.pulledAxioms g A)) (printedRules z S P A) :=
  HilbertParameterRules.chosenChange S.logicalAxioms S.sentenceInclusion S.quantifierConstructor
    S.implicationConstructor g A

abbrev pulledDerivations : Endofunctor.Algebra (printedRules z S Q (HilbertParameterRules.pulledAxioms g A)).inference :=
  (changeOfParameter z S g A).translation.reindexAlgebra (printedAlgebra z S P A)

def parameterIso : printedAlgebra z S Q (HilbertParameterRules.pulledAxioms g A) ≅ pulledDerivations z S g A := by
  let d := changeOfParameter z S g A
  let h := printedInitial z S Q (HilbertParameterRules.pulledAxioms g A)
  let B := printedAlgebra z S P A
  have := treeComparison_isIso z d _ h B (printedInitial z S P A)
  exact asIso (d.treeComparison _ h B)

def pulledInitial : IsInitial (pulledDerivations z S g A) :=
  IsInitial.ofIso (printedInitial z S Q (HilbertParameterRules.pulledAxioms g A)) (parameterIso z S g A)
end Signature
end CategoricalEssentialIncompleteness.V46.Miller.ParameterizedDeduction
