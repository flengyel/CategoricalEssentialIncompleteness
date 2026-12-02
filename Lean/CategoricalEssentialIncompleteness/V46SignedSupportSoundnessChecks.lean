/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46SignedSupportSoundness
public import CategoricalEssentialIncompleteness.V46ParameterizedProofInitiality

/-! # Statements for the signed theory and its common finite valuation -/

@[expose] public section
noncomputable section
universe v u
open CategoryTheory CategoryTheory.Limits
open CategoricalEssentialIncompleteness CategoricalEssentialIncompleteness.V46
open FiniteSupportConsistency SignedSupportSoundness

variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {V X W : D} (F : NullaryPresentations V) (a b : Subobject X)
  (L : StableListAlgebra X) (E : DecidableVariables X)
  (La : StableListAlgebra (a : D)) (Lb : StableListAlgebra (b : D))

example (initial : IsInitial (parameterizedProofs F a b L)) (hd : a ⊓ b = ⊥)
    (d e : W ⟶ (F.proofs X (SignedFirstOrder.axioms F a b)).a.left) :
    let c := (F.proofs X (SignedFirstOrder.axioms F a b)).a.hom
    let k := prod.lift (d ≫ positiveLabels F a b La) (e ≫ positiveLabels F a b La) ≫
      La.append ≫ mapLabels La L a.arrow
    let eval := ParameterizedBooleanValuation.evaluate (F.syntaxData X) L.algebra.carrier (atomAssignment L E)
    eval k (d ≫ c) = Two.constant W true ∧ eval k (e ≫ c) = Two.constant W true :=
  common_truth F a b L E La Lb initial hd d e

example (initial : IsInitial (parameterizedProofs F a b L)) (hd : a ⊓ b = ⊥) :
    (F.presentation X).Consistent (SignedFirstOrder.theory F a b).val ∧
      ((F.presentation X).EssentiallyIncomplete (SignedFirstOrder.theory F a b) ↔
        SubobjectInseparable a b) :=
  signedTheory F a b L E La Lb initial hd

example [HasColimitsOfShape ℕ D] [PreservesFiniteLimits (colim : (ℕ ⥤ D) ⥤ D)]
    (hd : a ⊓ b = ⊥) :
    (F.presentation X).Consistent (SignedFirstOrder.theory F a b).val ∧
      ((F.presentation X).EssentiallyIncomplete (SignedFirstOrder.theory F a b) ↔
        SubobjectInseparable a b) :=
  signedTheory F a b L E La Lb (ParameterizedProofInduction.initial_of_sequential
    L.algebra.carrier _ _ (F.initial X (SignedFirstOrder.axioms F a b))) hd

#print axioms FiniteSupportConsistency.parameterListEquation
#print axioms FiniteSupportMembership.all_members_self
#print axioms SignedSupportTests.positive_of_covers
#print axioms SignedSupportTests.negative_of_excludes
#print axioms ParameterizedProofInduction.induction
#print axioms ParameterizedProofInduction.initial_of_iso
#print axioms ParameterizedProofInduction.initial_of_sequential
#print axioms positive_axiom
#print axioms negative_axiom
#print axioms logical_axiom
#print axioms generalization
#print axioms modusPonens
#print axioms sound
#print axioms common_truth
#print axioms supportSound
#print axioms signedTheory
