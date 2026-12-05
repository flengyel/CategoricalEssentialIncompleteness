/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module
public import CategoricalEssentialIncompleteness.V46FiniteSupportConsistency
public import CategoricalEssentialIncompleteness.V46DerivationFiniteSupport
public import CategoricalEssentialIncompleteness.V46SignedSubobjectIncompleteness

/-! # Signed axiom labels, their derivation supports and a common finite valuation -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.FiniteSupportConsistency
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]

private theorem map_mono {A B Y Z : D} (f : A ⟶ Y) (g : B ⟶ Z) [Mono f] [Mono g] :
    Mono (coprod.map f g) := by
  have eqn : coprod.map f g = coprod.desc (f ≫ coprod.inl) (g ≫ coprod.inr) := by
    apply coprod.hom_ext <;> simp
  rw [eqn]
  apply PresentationLemmas.mono_copair_of_disjoint
  refine IsPullback.mk' (by simp) ?_ ?_
  · intro X a b _ _
    exact (initialIsInitial.ofStrict a).hom_ext _ _
  · intro X a b hab
    have eqn : (a ≫ f) ≫ coprod.inl = (b ≫ g) ≫ coprod.inr := by simpa only [Category.assoc] using hab
    let k := (FinitaryExtensive.isPullback_initial_to_binaryCofan (coprodIsCoprod Y Z)).lift
      (a ≫ f) (b ≫ g) eqn
    exact ⟨k, (initialIsInitial.ofStrict k).hom_ext _ _, (initialIsInitial.ofStrict k).hom_ext _ _⟩

variable {V X : D} (F : NullaryPresentations V) (a b : Subobject X)
local notation "S" => F.syntaxData X
local notation "θ" => NullaryInterpretation.atomSentence S

def signedCopair : (a : D) ⨿ (b : D) ⟶ (S).sentenceObject :=
  coprod.desc (a.arrow ≫ θ) (b.arrow ≫ θ ≫ (S).sentenceNegation)

theorem signed_copair_image : imageSubobject (signedCopair F a b) = SignedFirstOrder.axioms F a b := by
  simp only [signedCopair, SignedFirstOrder.axioms, PresentationLemmas.image_copair,
    SubobjectImagePresentations.exists_eq_image]

theorem signed_copair_mono : Mono (signedCopair F a b) := by
  let st := (S).algebra.str.2
  let : IsIso (S).algebra.str := Endofunctor.Algebra.Initial.str_isIso (S).initial
  let : IsIso st := (CategoryTheory.Prod.snd D D).map_isIso (S).algebra.str
  let T := (S).algebra.a.1
  let P := (S).algebra.a.2
  let Y := (T ⨯ T) ⨿ (X ⨯ ⊤_ D)
  let atom : X ⟶ Y := prod.lift (𝟙 X) (terminal.from X) ≫ coprod.inr
  let z : Y ⨿ P ⟶ P := coprod.inl ≫ coprod.inl ≫ st
  let θf := NullaryInterpretation.atomFormula S
  have hh : θf = atom ≫ coprod.inl ≫ z := by
    dsimp [θf, atom, z, NullaryInterpretation.atomFormula, CategoricalSyntax.relationConstructors, st]
    simp only [Category.assoc]
    rfl
  let : Mono (prod.lift (𝟙 X) (terminal.from X)) :=
    mono_of_mono_fac (prod.lift_fst (𝟙 X) (terminal.from X))
  have : Mono atom := by dsimp [atom]; infer_instance
  have : Mono z := by dsimp [z]; infer_instance
  have : Mono θf := by rw [hh]; infer_instance
  have : Mono (coprod.map (a.arrow ≫ atom) (b.arrow ≫ θf)) := map_mono _ _
  have hex : signedCopair F a b ≫ (S).sentenceInclusion =
      coprod.map (a.arrow ≫ atom) (b.arrow ≫ θf) ≫ z := by
    apply coprod.hom_ext
    · simp only [signedCopair, coprod.inl_desc_assoc, coprod.inl_map_assoc,
        Category.assoc, NullaryInterpretation.atomSentence_inclusion]
      rw [show NullaryInterpretation.atomFormula S = _ from hh]
    · simp only [signedCopair, coprod.inr_desc_assoc, coprod.inr_map_assoc, Category.assoc,
        CategoricalSyntax.sentenceNegation_inclusion, NullaryInterpretation.atomSentence_inclusion_assoc]
      simp only [θf, z, st, CategoricalSyntax.negationConstructor, CategoricalSyntax.negationInjection, Category.assoc]
      rfl
  let : Mono (signedCopair F a b ≫ (S).sentenceInclusion) := by rw [hex]; infer_instance
  exact mono_of_mono (signedCopair F a b) (S).sentenceInclusion


/-- The signed axiom object carries its positive or negative subobject label. -/
def signedAxiomIso : ((SignedFirstOrder.axioms F a b : Subobject (S).sentenceObject) : D) ≅
    (a : D) ⨿ (b : D) := by
  let : Mono (signedCopair F a b) := signed_copair_mono F a b
  apply Subobject.isoOfMkEqMk (SignedFirstOrder.axioms F a b).arrow (signedCopair F a b)
  rw [Subobject.mk_arrow, ← imageSubobject_mono, signed_copair_image]

local notation "R" => CategoricalSyntax.logicalRules (F.syntaxData X) (Subobject.arrow (SignedFirstOrder.axioms F a b))
local notation "P" => F.proofs X (SignedFirstOrder.axioms F a b)

variable {Y : D} (K : StableListAlgebra Y)

/-- A logical leaf contributes the empty list. Each signed axiom contributes
the list prescribed on its own summand. -/
def signedLeafLists (pos : (a : D) ⟶ K.algebra.carrier) (neg : (b : D) ⟶ K.algebra.carrier) :
    (R).instances 0 ⟶ K.algebra.carrier :=
  coprod.desc (terminal.from _ ≫ K.algebra.nil) ((signedAxiomIso F a b).hom ≫ coprod.desc pos neg)

/-- The original initial algebra for the signed axioms supplies typed supports. -/
def signedSupport (pos : (a : D) ⟶ K.algebra.carrier) (neg : (b : D) ⟶ K.algebra.carrier) :
    (P).a.left ⟶ K.algebra.carrier :=
  DerivationFiniteSupport.collect R K P (F.initial _ _) (signedLeafLists F a b K pos neg)

def positiveLabels (Kₐ : StableListAlgebra (a : D)) : (P).a.left ⟶ Kₐ.algebra.carrier :=
  signedSupport F a b Kₐ Kₐ.singleton (terminal.from _ ≫ Kₐ.algebra.nil)

def negativeLabels (Kᵦ : StableListAlgebra (b : D)) : (P).a.left ⟶ Kᵦ.algebra.carrier :=
  signedSupport F a b Kᵦ (terminal.from _ ≫ Kᵦ.algebra.nil) Kᵦ.singleton

variable (pos : (a : D) ⟶ K.algebra.carrier) (neg : (b : D) ⟶ K.algebra.carrier)

@[reassoc] theorem signedLeaf_support :
    (R).nullaryToProof P ≫ signedSupport F a b K pos neg = signedLeafLists F a b K pos neg := by
  change ((R).nullaryRule (P).a ≫ DerivationFiniteSupport.ruleConstructor R P 0) ≫
      DerivationFiniteSupport.collect R K P (F.initial _ _) _ = _
  rw [Category.assoc, DerivationFiniteSupport.nullary_collect, ← Category.assoc,
    RulePresentation.nullaryRule_fst, Category.id_comp]

@[reassoc] theorem positive_leaf_support :
    (coprod.inl ≫ (signedAxiomIso F a b).inv ≫ coprod.inr ≫ (R).nullaryToProof P) ≫
      signedSupport F a b K pos neg = pos := by
  simp [Category.assoc, signedLeaf_support, signedLeafLists]

@[reassoc] theorem negative_leaf_support :
    (coprod.inr ≫ (signedAxiomIso F a b).inv ≫ coprod.inr ≫ (R).nullaryToProof P) ≫
      signedSupport F a b K pos neg = neg := by
  simp [Category.assoc, signedLeaf_support, signedLeafLists]

section SharedSupport

variable (L : StableListAlgebra X) (E : DecidableVariables X)
variable (Kₐ : StableListAlgebra (a : D))

/-- Derivations with a sentence as conclusion. -/
abbrev sentenceDerivations :=
  pullback (P).a.hom (S).sentenceInclusion

local notation "Q" => sentenceDerivations F a b

/-- The list of positive labels of a sentence derivation, viewed as atoms. -/
def sentenceSupport : Q ⟶ L.algebra.carrier :=
  pullback.fst _ _ ≫ positiveLabels F a b Kₐ ≫ mapLabels Kₐ L a.arrow

def sharedSupport : Q ⨯ Q ⟶ L.algebra.carrier :=
  prod.map (sentenceSupport F a b L Kₐ) (sentenceSupport F a b L Kₐ) ≫ L.append

/-- All negative atoms have value false in the common list built from the
positive supports of the two actual signed derivations. -/
theorem shared_negative_value (hd : a ⊓ b = ⊥) {W : D}
    (p q : W ⟶ Q) (y : W ⟶ (b : D)) :
    prod.lift (y ≫ b.arrow) (prod.lift p q ≫ sharedSupport F a b L Kₐ) ≫ L.membership E =
      Two.constant W false := by
  simpa only [sharedSupport, prod.lift_map_assoc, sentenceSupport, Category.assoc] using
    negative_absent_join E a b L Kₐ hd y
      (p ≫ pullback.fst _ _ ≫ positiveLabels F a b Kₐ)
      (q ≫ pullback.fst _ _ ≫ positiveLabels F a b Kₐ)


/-- Single-derivation soundness is sufficient. The tested list must include
the positive support and exclude all negative axioms, after each reindexing.
This is the consequence of the finite truth-table invariant used here. -/
def SupportSound : Prop :=
    ∀ {W : D} (p : W ⟶ Q) (l : W ⟶ L.algebra.carrier),
      (∀ {Y : D} (k : Y ⟶ W) (x : Y ⟶ X),
        prod.lift x (k ≫ p ≫ sentenceSupport F a b L Kₐ) ≫ L.membership E ≤
        prod.lift x (k ≫ l) ≫ L.membership E) →
      (∀ {Y : D} (k : Y ⟶ W) (y : Y ⟶ (b : D)),
        prod.lift (y ≫ b.arrow) (k ≫ l) ≫ L.membership E = Two.constant Y false) →
      prod.lift l (p ≫ signedConclusion F a b) ≫ sentenceValue F L E = Two.constant W true

theorem consistent_of_support_soundness (hd : a ⊓ b = ⊥) (valid : SupportSound F a b L E Kₐ) :
    (F.presentation X).Consistent (SignedFirstOrder.theory F a b).val := by
  let joint := sharedSupport F a b L Kₐ
  have eqn {Y : D} (k : Y ⟶ Q ⨯ Q) (x : Y ⟶ X) :
      prod.lift x (k ≫ joint) ≫ L.membership E =
        (prod.lift x (k ≫ prod.fst ≫ sentenceSupport F a b L Kₐ) ≫ L.membership E) ⊔
        (prod.lift x (k ≫ prod.snd ≫ sentenceSupport F a b L Kₐ) ≫ L.membership E) := by
    have hp : k ≫ prod.map (sentenceSupport F a b L Kₐ) (sentenceSupport F a b L Kₐ) =
      prod.lift (k ≫ prod.fst ≫ sentenceSupport F a b L Kₐ)
        (k ≫ prod.snd ≫ sentenceSupport F a b L Kₐ) := by apply prod.hom_ext <;> simp
    simpa only [joint, sharedSupport, ← Category.assoc, hp, Two.sup_def] using
      L.membership_append E x (k ≫ prod.fst ≫ sentenceSupport F a b L Kₐ)
        (k ≫ prod.snd ≫ sentenceSupport F a b L Kₐ)
  have noNeg {Y : D} (k : Y ⟶ Q ⨯ Q) (y : Y ⟶ (b : D)) :
      prod.lift (y ≫ b.arrow) (k ≫ joint) ≫ L.membership E = Two.constant Y false := by
    simpa only [← Category.assoc, parameterPair_eta, joint] using
      shared_negative_value F a b L E Kₐ hd (k ≫ prod.fst) (k ≫ prod.snd) y
  apply image_consistent_of_joint_valuation (signedConclusion F a b) (S).sentenceNegation joint
    (sentenceValue F L E) (sentence_negation F L E)
  · exact valid prod.fst joint (fun k x => (eqn k x).symm ▸ le_sup_left) noNeg
  · exact valid prod.snd joint (fun k x => (eqn k x).symm ▸ le_sup_right) noNeg

theorem essential_incomplete_iff_of_support_soundness (hd : a ⊓ b = ⊥)
    (valid : SupportSound F a b L E Kₐ) :
    (F.presentation X).EssentiallyIncomplete (SignedFirstOrder.theory F a b) ↔ SubobjectInseparable a b :=
  SignedFirstOrder.essential_incomplete_iff_subobject_inseparable F a b hd
    (consistent_of_support_soundness F a b L E Kₐ hd valid)

end SharedSupport

end CategoricalEssentialIncompleteness.V46.FiniteSupportConsistency
