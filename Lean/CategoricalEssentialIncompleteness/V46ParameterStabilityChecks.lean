/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module
public import CategoricalEssentialIncompleteness.V46MillerParameterStability
public import CategoricalEssentialIncompleteness.V46ForkParameterStability

/-! # Changing the arbitrary parameter in Lemma 9.6 and Proposition 10.7 -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46
open ArithmeticIndexedFibers.RuleBaseChange

section Miller
open Miller Miller.ParameterizedDeduction
variable (z : Point) {V : Total.CanonicalTotal z} {σ π : ℕ → Total.CanonicalTotal z} {n : ℕ}
variable (S : CategoricalSyntax V σ π n) {P Q : Total.CanonicalTotal z} (g : Q ⟶ P)
variable (A : Subobject (P ⨯ S.sentenceObject))
local notation "B" => printedAlgebra z S P A
local notation "A'" => HilbertParameterRules.pulledAxioms g A
local notation "B'" => printedAlgebra z S Q A'
local notation "d" => changeOfParameter z S g A
local notation "h" => printedInitial z S Q A'

example : (pulledDerivations z S g A).a = (Over.pullback (prod.map g (𝟙 S.algebra.a.2))).obj (B).a := rfl
example : (B') ≅ pulledDerivations z S g A := parameterIso z S g A
example : IsInitial (pulledDerivations z S g A) := pulledInitial z S g A
example : (parameterIso z S g A).hom = (d).treeComparison (B') h B := rfl
example : IsPullback ((d).treeMap (B') h B) (B').a.hom (B).a.hom (prod.map g (𝟙 S.algebra.a.2)) :=
  (d).treeSquare (B') h B (treeComparison_isIso z d (B') h B (printedInitial z S P A))
example (i : Fin 3) :
    Sigma.ι ((printedRules z S Q A').ruleObject (B').a) i ≫ (B').str.left ≫ (d).treeMap (B') h B =
      (d).translation.mapRule ((d).treeMap (B') h B) ((d).treeMap_conclusion (B') h B) i ≫
        Sigma.ι ((printedRules z S P A).ruleObject (B).a) i ≫ (B).str.left :=
  (d).treeMap_constructor (B') h B i
end Miller

section Fork
open ForkParameterizedDeduction ForkFirstOrderFormula
variable (D : Object) {P Q : Object} (g : Q ⟶ P)
variable (A : Subobject (P ⨯ (ForkCategoricalSyntax.categoricalSyntax D).sentenceObject))
local notation "S" => ForkCategoricalSyntax.categoricalSyntax D
local notation "B" => printedAlgebra D P A
local notation "A'" => HilbertParameterRules.pulledAxioms g A
local notation "B'" => printedAlgebra D Q A'
local notation "d" => changeOfParameter D g A
local notation "h" => printedInitial D Q A'

example : (pulledDerivations D g A).a = (Over.pullback (prod.map g (𝟙 (S).algebra.a.2))).obj (B).a := rfl
example : (B') ≅ pulledDerivations D g A := parameterIso D g A
example : IsInitial (pulledDerivations D g A) := pulledInitial D g A
example : (parameterIso D g A).hom = (d).treeComparison (B') h B := rfl
example : IsPullback ((d).treeMap (B') h B) (B').a.hom (B).a.hom (prod.map g (𝟙 (S).algebra.a.2)) :=
  (d).treeSquare (B') h B (treeComparison_isIso d (B') h B (printedInitial D P A))
example (i : Fin 3) :
    Sigma.ι ((printedRules D Q A').ruleObject (B').a) i ≫ (B').str.left ≫ (d).treeMap (B') h B =
      (d).translation.mapRule ((d).treeMap (B') h B) ((d).treeMap_conclusion (B') h B) i ≫
        Sigma.ι ((printedRules D P A).ruleObject (B).a) i ≫ (B).str.left :=
  (d).treeMap_constructor (B') h B i
end Fork
end CategoricalEssentialIncompleteness.V46
