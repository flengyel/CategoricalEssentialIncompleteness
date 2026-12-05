/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ForkEndpointElements
public import CategoricalEssentialIncompleteness.V46ForkErasureWitness

/-! # Signed atoms in the endpoint model

The interpretation of a positive atom in Proposition 10.8 is membership in the positive
endpoint set. Disjointness gives the interpretation of each signed negative axiom.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.RestrictionCategory CategoryTheory.Limits
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46.EndpointElements
open ForkDerivation.Diagram ForkFirstOrderErasure ForkErasureClosure
open ForkInternalIncompleteness (A B)
open NumericalTuples (Point)
local notation "S" => firstOrder

def positiveAtom (j : WalkingSpan) (v : W j ⟶ labels) : Prop :=
  ((ForkDerivation.componentVariableIso j).hom.toFun (points j labels v)).val ∈
    ForkDerivation.componentSupport j A

private theorem label_mem (j : WalkingSpan) (a : Idem EffectiveFork.V)
    (v : W j ⟶ realization.obj (ForkDerivation.axiomDomain a)) :
    ((ForkDerivation.componentVariableIso j).hom.toFun
      (points j labels (v ≫ labelInclusion a))).val ∈ ForkDerivation.componentSupport j a := by
  rw [points_comp]
  let z := points j _ v
  have he := congrArg (fun k => k.toFun z) (ForkDerivation.component_axiomInclusion j a)
  change (((ForkDerivation.componentVariableIso j).hom).toFun
    (((ForkDerivation.componentFunctor j).map (ForkDerivation.axiomInclusion a)).toFun z)).val ∈ _
  change ((ForkDerivation.componentVariableIso j).hom).toFun
    (((ForkDerivation.componentFunctor j).map (ForkDerivation.axiomInclusion a)).toFun z) = _ at he
  rw [he]
  exact ((ForkDerivation.componentAxiomDomainIso j a).hom.toFun z).property

theorem signed_positive (j : WalkingSpan)
    (v : W j ⟶ realization.obj (ForkDerivation.axiomDomain A)) :
    positiveAtom j (v ≫ labelInclusion A) := label_mem j A v

theorem signed_negative (j : WalkingSpan)
    (v : W j ⟶ realization.obj (ForkDerivation.axiomDomain B)) :
    ¬ positiveAtom j (v ≫ labelInclusion B) := by
  intro ha
  have hd : Disjoint (ForkDerivation.componentSupport j A)
    (ForkDerivation.componentSupport j B) := by
    apply ForkSyntax.support_disjoint
    rcases j with _ | (_ | _)
    · exact congrArg EffectiveFork.centerIdem
          EffectiveFork.Recursion.image_pair_inseparable_v46.disjoint
    · exact congrArg EffectiveFork.leftIdem
          EffectiveFork.Recursion.image_pair_inseparable_v46.disjoint
    · exact congrArg EffectiveFork.rightIdem
          EffectiveFork.Recursion.image_pair_inseparable_v46.disjoint
  exact Set.disjoint_left.mp hd ha (label_mem j B v)

def unitParameter (j : WalkingSpan) : W j ⟶ ForkErasureWitness.parameter :=
  (points j _).symm NumericalUnderlying.terminalPoint

theorem unit_name (j : WalkingSpan) (n : ℕ) :
    unitParameter j ≫ ForkErasureWitness.name n = name j n := by
  apply (numEquiv j).injective
  change (points j num (unitParameter j ≫ ForkErasureWitness.name n)).val = _
  rw [points_comp]
  change (((ForkErasureWitness.name n).app j).toFun
    (points j _ ((points j _).symm NumericalUnderlying.terminalPoint))).val = _
  rw [Equiv.apply_symm_apply]
  exact ((numEquiv j).apply_symm_apply n).symm

theorem lifted_witness (i : Bool) :
    (points (ForkEndpointSentences.node i) _).symm (ForkErasureWitness.witness i) ≫
      (S).sentenceInclusion =
      ForkErasureWitness.quantifiedEquality (name (ForkEndpointSentences.node i) 0)
        (name (ForkEndpointSentences.node i) 1) := by
  let j := ForkEndpointSentences.node i
  have hw : unitParameter j ≫ ForkErasureWitness.sentence (ForkErasureWitness.name 0)
      (ForkErasureWitness.name 1) = (points j _).symm (ForkErasureWitness.witness i) := by
    apply (points j _).injective
    rw [points_comp, Equiv.apply_symm_apply]
    change _ = ((ForkErasureWitness.sentence (ForkErasureWitness.name 0)
      (ForkErasureWitness.name 1)).app j).toFun NumericalUnderlying.terminalPoint
    exact congrArg _ ((points j ForkErasureWitness.parameter).apply_symm_apply _)
  rw [← hw, Category.assoc, ForkErasureWitness.sentence_inclusion]
  simp only [ForkErasureWitness.quantifiedEquality, prod.comp_lift, ← Category.assoc,
    unit_name]
  rfl

end CategoricalEssentialIncompleteness.V46.EndpointElements
