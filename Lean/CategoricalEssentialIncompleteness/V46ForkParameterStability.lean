/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module
public import CategoricalEssentialIncompleteness.V46ForkParameterizedDeduction
public import CategoricalEssentialIncompleteness.V46EffectiveRuleRanks
public import CategoricalEssentialIncompleteness.V46NumericalUnderlyingCoproducts
public import CategoricalEssentialIncompleteness.V46FiniteRulePullbackRanks
public import CategoricalEssentialIncompleteness.V46ParameterDerivationComparison
public import CategoricalEssentialIncompleteness.V46HilbertParameterChange

/-! # Change of parameter in the fork derivation algebra

For Proposition 10.7 the comparison is a natural transformation that preserves
the ordered constructors. The constant numerical size algebra gives a finite
rank at each of the three vertices. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.ForkParameterizedDeduction
open FiniteRuleRanks ArithmeticIndexedFibers.RuleBaseChange ForkFirstOrderFormula
local notation "J" => (Functor.const WalkingSpan : NumericalTuples.Object ⥤ Object)
local notation "U" => NumericalUnderlying.functor
abbrev vertexPoints (k : WalkingSpan) := InitialRuleDiagrams.evaluation (C := NumericalTuples.Object) k ⋙ (U)
def numericalRankChart (k : WalkingSpan) : (J) ⋙ vertexPoints k ≅ (U) :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (Functor.constCompEvaluationObj _ k) (U) ≪≫
    Functor.leftUnitor _

section Comparison
variable {F F' : Object} {j : F' ⟶ F} {R' : RulePresentation F' 2} {R : RulePresentation F 2}
variable (d : Data j R' R) (B' : Endofunctor.Algebra R'.inference) (hB' : IsInitial B')
variable (B : Endofunctor.Algebra R.inference) (hB : IsInitial B)
include hB in
theorem treeComparison_isIso : IsIso (d.treeComparison B' hB' B) := by
  let m := (d.treeComparison B' hB' B).f.left
  have (k : WalkingSpan) : IsIso (m.app k) := by
    let : PreservesFiniteCoproducts (U) := ⟨fun _ => inferInstance⟩
    let : PreservesFiniteCoproducts (vertexPoints k) := ⟨fun _ => inferInstance⟩
    let O := FiniteRuleRanks.numerical.map (J)
    let v := FiniteRuleRanks.Interpretation.map FiniteRuleRanks.numerical (J) (vertexPoints k)
      (numericalRankChart k) numericalInterpretation
    have h := comparison_bijective d B O hB (vertexPoints k) v B' hB'
    have : IsIso ((U).map (m.app k)) := (isIso_iff_bijective _).mpr h
    exact isIso_of_reflects_iso (m.app k) (U)
  exact d.isIso_treeComparison B' hB' B (NatIso.isIso_of_isIso_app m)
end Comparison

variable (D : Object) {P Q : Object} (g : Q ⟶ P)
local notation "S" => ForkCategoricalSyntax.categoricalSyntax D
variable (A : Subobject (P ⨯ (ForkCategoricalSyntax.categoricalSyntax D).sentenceObject))
abbrev changeOfParameter : Data (prod.map g (𝟙 (S).algebra.a.2))
    (printedRules D Q (HilbertParameterRules.pulledAxioms g A)) (printedRules D P A) :=
  HilbertParameterRules.chosenChange (S).logicalAxioms (S).sentenceInclusion (S).quantifierConstructor
    (S).implicationConstructor g A

abbrev pulledDerivations : Endofunctor.Algebra (printedRules D Q (HilbertParameterRules.pulledAxioms g A)).inference :=
  (changeOfParameter D g A).translation.reindexAlgebra (printedAlgebra D P A)

def parameterIso : printedAlgebra D Q (HilbertParameterRules.pulledAxioms g A) ≅ pulledDerivations D g A := by
  let d := changeOfParameter D g A
  let h := printedInitial D Q (HilbertParameterRules.pulledAxioms g A)
  let B := printedAlgebra D P A
  have := treeComparison_isIso d _ h B (printedInitial D P A)
  exact asIso (d.treeComparison _ h B)

def pulledInitial : IsInitial (pulledDerivations D g A) :=
  IsInitial.ofIso (printedInitial D Q (HilbertParameterRules.pulledAxioms g A)) (parameterIso D g A)
end CategoricalEssentialIncompleteness.V46.ForkParameterizedDeduction
