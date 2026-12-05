/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46FiniteSupportDerivation

/-! # Finite-support consistency: signed list valuations and regular descent -/

@[expose] public section
noncomputable section
universe v u
open CategoryTheory CategoryTheory.Limits
open CategoricalEssentialIncompleteness CategoricalEssentialIncompleteness.V46
open FiniteSupportConsistency

variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {V X : D} (F : NullaryPresentations V) (L : StableListAlgebra X)
variable (E : DecidableVariables X) (a b : Subobject X)

example (K : StableListAlgebra (a : D)) (disjoint : a ⊓ b = ⊥) {Y : D}
    (n : Y ⟶ (b : D)) (p q : Y ⟶ K.algebra.carrier) :
    prod.lift (n ≫ b.arrow)
        (prod.lift (p ≫ mapLabels K L a.arrow) (q ≫ mapLabels K L a.arrow) ≫ L.append) ≫
      L.membership E = Two.constant Y false :=
  negative_absent_join E a b L K disjoint n p q

example (sound : ∀ {Y : D} (p q : Y ⟶ pullback
        ((F.presentation X).proofs (SignedFirstOrder.axioms F a b)).a.hom
        (F.syntaxData X).sentenceInclusion),
      ∃ (Z : D) (cover : Z ⟶ Y) (_ : IsRegularEpi cover) (l : Z ⟶ L.algebra.carrier),
        prod.lift l (cover ≫ p ≫ pullback.snd _ _) ≫ sentenceValue F L E = Two.constant Z true ∧
        prod.lift l (cover ≫ q ≫ pullback.snd _ _) ≫ sentenceValue F L E = Two.constant Z true) :
    (F.presentation X).Consistent (SignedFirstOrder.theory F a b).val :=
  signed_consistent_of_local_supports F L E a b sound

example : Mono (signedCopair F a b) := signed_copair_mono F a b

example (K : StableListAlgebra (a : D)) (hd : a ⊓ b = ⊥)
    (valid : SupportSound F a b L E K) :
    (F.presentation X).Consistent (SignedFirstOrder.theory F a b).val ∧
    ((F.presentation X).EssentiallyIncomplete (SignedFirstOrder.theory F a b) ↔ SubobjectInseparable a b) :=
  ⟨consistent_of_support_soundness F a b L E K hd valid,
    essential_incomplete_iff_of_support_soundness F a b L E K hd valid⟩

#print axioms signed_copair_mono
#print axioms signed_copair_image
#print axioms signedAxiomIso
#print axioms positiveLabels
#print axioms negativeLabels
#print axioms positive_leaf_support
#print axioms negative_leaf_support
#print axioms sharedSupport
#print axioms shared_negative_value
#print axioms consistent_of_support_soundness
#print axioms essential_incomplete_iff_of_support_soundness
#print axioms mapLabels
#print axioms mapLabels_cons
#print axioms signed_labels_test_false
#print axioms negative_absent
#print axioms negative_absent_join
#print axioms atom_value
#print axioms logical_axioms_value
#print axioms sentence_negation
#print axioms image_consistent_of_opposing_pairs
#print axioms image_consistent_of_local_valuations
#print axioms image_consistent_of_joint_valuation
#print axioms signed_consistent_of_local_supports
