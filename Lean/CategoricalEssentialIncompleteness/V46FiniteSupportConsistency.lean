/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46SignedFirstOrderGeneration
public import CategoricalEssentialIncompleteness.V46SubobjectImagePresentations
public import CategoricalEssentialIncompleteness.V46ParameterizedBooleanLogicalSoundness
public import CategoricalEssentialIncompleteness.V46CategoricalListLaws
public import CategoricalEssentialIncompleteness.SubobjectPredicates

/-! # Finite-list valuations and consistency of signed sentence theories -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.FiniteSupportConsistency
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]

/-- Every generalized pair of opposing derivations has initial parameter object. -/
theorem image_consistent_of_opposing_pairs {P S : D} (c : P ⟶ S) (ν : S ⟶ S)
    (exclude : ∀ {W : D} (p q : W ⟶ P), p ≫ c ≫ ν = q ≫ c → Nonempty (W ⟶ ⊥_ D)) :
    imageSubobject c ⊓ (Subobject.pullback ν).obj (imageSubobject c) = ⊥ := by
  let k := pullback.fst (c ≫ ν) c
  let r := pullback.snd (c ≫ ν) c
  obtain ⟨z⟩ := exclude k r (by exact pullback.condition)
  have hk : imageSubobject k = (⊥ : Subobject P) := by
    apply bot_unique
    rw [Subobject.bot_eq_initial_to]
    apply imageSubobject_le_mk _ _ z
    exact (initialIsInitial.ofStrict z).hom_ext _ _
  have hp : (Subobject.pullback c).obj ((Subobject.pullback ν).obj (imageSubobject c)) = ⊥ := by
    rw [← Subobject.pullback_comp]
    rw [← SubobjectPredicates.image_pullback (IsPullback.of_hasPullback (c ≫ ν) c)]
    exact hk
  have ht : (Subobject.«exists» c).obj ⊤ = imageSubobject c := by
    rw [V46.SubobjectImagePresentations.exists_eq_image, imageSubobject_iso_comp]
  rw [← ht, ← Regular.exists_inf_pullback_eq_exists_inf c ⊤]
  rw [top_inf_eq, ht, hp]
  exact (Subobject.existsPullbackAdj c).gc.l_bot

/-- A parameter can be chosen for the two proofs together. Truth and negation are
equations of morphisms for generalized elements of every source object. -/
theorem image_consistent_of_joint_valuation {P S L : D} (c : P ⟶ S) (ν : S ⟶ S)
    (joint : P ⨯ P ⟶ L) (v : L ⨯ S ⟶ Two D)
    (neg : ∀ {W : D} (l : W ⟶ L) (s : W ⟶ S),
      prod.lift l (s ≫ ν) ≫ v = Two.unary Bool.not (prod.lift l s ≫ v))
    (left : prod.lift joint (prod.fst ≫ c) ≫ v = Two.constant (P ⨯ P) true)
    (right : prod.lift joint (prod.snd ≫ c) ≫ v = Two.constant (P ⨯ P) true) :
    imageSubobject c ⊓ (Subobject.pullback ν).obj (imageSubobject c) = ⊥ := by
  apply image_consistent_of_opposing_pairs c ν
  intro W p q h
  let k := prod.lift p q
  have transport (s : P ⨯ P ⟶ S)
      (hv : prod.lift joint s ≫ v = Two.constant _ true) :
      prod.lift (k ≫ joint) (k ≫ s) ≫ v = Two.constant W true := by
    rw [← prod.comp_lift, Category.assoc, hv]
    simp
  have hl := transport _ left
  have hr := transport _ right
  simp only [k, prod.lift_fst_assoc, prod.lift_snd_assoc] at hl hr
  have hf : Two.constant W false = Two.constant W true := by
    calc
      Two.constant W false = Two.unary Bool.not (prod.lift (k ≫ joint) (p ≫ c) ≫ v) := by
        rw [hl, Two.unary_constant]
        rfl
      _ = prod.lift (k ≫ joint) ((p ≫ c) ≫ ν) ≫ v := (neg _ _).symm
      _ = Two.constant W true := by rw [Category.assoc, h]; exact hr
  exact ⟨(FinitaryExtensive.isPullback_initial_to_binaryCofan
    (coprodIsCoprod (⊤_ D) (⊤_ D))).lift (terminal.from W) (terminal.from W) hf⟩

/-- Proofs and their common valuation may be chosen only after a regular cover.
An opposing pair has the same input parameter on both sides. -/
theorem image_consistent_of_local_valuations {P S L : D} (c : P ⟶ S) (ν : S ⟶ S)
    (v : L ⨯ S ⟶ Two D)
    (neg : ∀ {W : D} (l : W ⟶ L) (s : W ⟶ S),
      prod.lift l (s ≫ ν) ≫ v = Two.unary Bool.not (prod.lift l s ≫ v))
    (common : ∀ {W : D} (p q : W ⟶ P),
      ∃ (Z : D) (e : Z ⟶ W) (_ : IsRegularEpi e) (l : Z ⟶ L),
        prod.lift l (e ≫ p ≫ c) ≫ v = Two.constant Z true ∧
        prod.lift l (e ≫ q ≫ c) ≫ v = Two.constant Z true) :
    imageSubobject c ⊓ (Subobject.pullback ν).obj (imageSubobject c) = ⊥ := by
  apply image_consistent_of_opposing_pairs c ν
  intro W p q h
  obtain ⟨Z, e, he, l, hl, hr⟩ := common p q
  have hf : Two.constant Z false = Two.constant Z true := by
    calc
      Two.constant Z false = Two.unary Bool.not (prod.lift l (e ≫ p ≫ c) ≫ v) := by
        rw [hl, Two.unary_constant]
        rfl
      _ = prod.lift l ((e ≫ p ≫ c) ≫ ν) ≫ v := (neg _ _).symm
      _ = Two.constant Z true := by simp only [Category.assoc, h, hr]
  let z : Z ⟶ ⊥_ D := (FinitaryExtensive.isPullback_initial_to_binaryCofan
    (coprodIsCoprod (⊤_ D) (⊤_ D))).lift (terminal.from Z) (terminal.from Z) hf
  have hz : IsInitial Z := initialIsInitial.ofStrict z
  have sq : CommSq z e (initial.to W) (𝟙 W) := ⟨hz.hom_ext _ _⟩
  exact ⟨sq.lift⟩


section DisjointLabels

variable {X : D} (E : DecidableVariables X) (a b : Subobject X)

/-- Decidable equality rejects a negative label and a positive label over
any parameter, even when neither signed subobject is complemented. -/
theorem signed_labels_test_false (h : a ⊓ b = ⊥) {W : D} (x : W ⟶ (a : D))
    (y : W ⟶ (b : D)) :
    prod.lift (y ≫ b.arrow) (x ≫ a.arrow) ≫ E.test = Two.constant W false := by
  let f := prod.lift (y ≫ b.arrow) (x ≫ a.arrow) ≫ E.test
  change f = Two.constant W false
  apply Two.hom_ext f
  · simp
  · let i := Two.fiberι f true
    have ht : prod.lift (i ≫ y ≫ b.arrow) (i ≫ x ≫ a.arrow) ≫ E.test = Two.constant _ true := by
      simpa only [i, f, Category.assoc, prod.comp_lift_assoc] using Two.fiberι_comp f true
    have eq := (E.test_true_iff _ _).mp ht
    have pb := PresentationLemmas.initial_isPullback_of_inf_eq_bot a.arrow b.arrow
      (by simpa only [Subobject.mk_arrow] using h)
    let z := pb.lift (i ≫ x) (i ≫ y) (by simpa only [Category.assoc] using eq.symm)
    exact (initialIsInitial.ofStrict z).hom_ext _ _

variable {A : D} (M : StableListAlgebra A) (L : StableListAlgebra X)

def mapAlgebra (m : A ⟶ X) : ListAlgebra A where
  carrier := L.algebra.carrier
  nil := L.algebra.nil
  cons := prod.map m (𝟙 _) ≫ L.algebra.cons

/-- Apply the label morphism to every entry of an internal list. -/
def mapLabels (m : A ⟶ X) : M.algebra.carrier ⟶ L.algebra.carrier :=
  M.algebra.fold M.initial (mapAlgebra L m)

@[reassoc (attr := simp)] theorem mapLabels_nil (m : A ⟶ X) :
    M.algebra.nil ≫ mapLabels M L m = L.algebra.nil :=
  M.algebra.fold_nil M.initial (mapAlgebra L m)

@[reassoc] theorem mapLabels_cons (m : A ⟶ X) :
    M.algebra.cons ≫ mapLabels M L m = prod.map m (mapLabels M L m) ≫ L.algebra.cons := by
  simpa [mapLabels, mapAlgebra, ← Category.assoc] using M.algebra.fold_cons M.initial (mapAlgebra L m)

variable (K : StableListAlgebra (a : D))

/-- Membership of a negative label in a mapped list of positive labels
is constantly false. The list may be internally finite. -/
theorem negative_absent (h : a ⊓ b = ⊥) :
    prod.map b.arrow (mapLabels K L a.arrow) ≫ L.membership E =
      Two.constant ((b : D) ⨯ K.algebra.carrier) false := by
  let f := prod.map b.arrow (mapLabels K L a.arrow) ≫ L.membership E
  let g := Two.constant ((b : D) ⨯ K.algebra.carrier) false
  let n := Two.constant (b : D) false
  let c : (b : D) ⨯ ((a : D) ⨯ Two D) ⟶ Two D := prod.snd ≫ prod.snd
  have hf : f = K.parameterFold n c := by
    apply K.parameterFold_unique
    · simp [StableListAlgebra.parameterNil, f, n, prod.lift_map_assoc]
    · let u : (b : D) ⨯ ((a : D) ⨯ K.algebra.carrier) ⟶ (a : D) := prod.snd ≫ prod.fst
      let t : (b : D) ⨯ ((a : D) ⨯ K.algebra.carrier) ⟶ K.algebra.carrier := prod.snd ≫ prod.snd
      have hm := L.membership_cons_general E (prod.fst ≫ b.arrow) (u ≫ a.arrow)
        (t ≫ mapLabels K L a.arrow)
      rw [signed_labels_test_false E a b h u prod.fst] at hm
      have hor : ∀ {Z : D} (k : Z ⟶ Two D), Two.binary Bool.or (Two.constant Z false) k = k :=
        fun k => bot_sup_eq k
      rw [hor] at hm
      have input : K.parameterCons (b : D) ≫ prod.map b.arrow (mapLabels K L a.arrow) =
          prod.lift (prod.fst ≫ b.arrow)
            (prod.lift (u ≫ a.arrow) (t ≫ mapLabels K L a.arrow) ≫ L.algebra.cons) := by
        apply prod.hom_ext
        · simp [StableListAlgebra.parameterCons]
        · simp [StableListAlgebra.parameterCons, Category.assoc, mapLabels_cons, u, t]
          rw [← Category.assoc]
          congr 1
          apply prod.hom_ext <;> simp
      change K.parameterCons (b : D) ≫ (prod.map b.arrow (mapLabels K L a.arrow) ≫ _) = _
      rw [← Category.assoc, input, hm]
      simp [StableListAlgebra.parameterRec, c, f, t, prod.lift_map_assoc, Category.assoc]
  have hg : g = K.parameterFold n c := by
    apply K.parameterFold_unique
    · simp [g, n]
    · simp [g, c, StableListAlgebra.parameterRec]
  exact hf.trans hg.symm

theorem negative_absent_general (h : a ⊓ b = ⊥) {W : D} (y : W ⟶ (b : D))
    (p : W ⟶ K.algebra.carrier) :
    prod.lift (y ≫ b.arrow) (p ≫ mapLabels K L a.arrow) ≫ L.membership E =
      Two.constant W false := by
  simpa only [prod.lift_map_assoc, Two.comp_constant] using
    congrArg (fun k => prod.lift y p ≫ k) (negative_absent E a b L K h)

/-- The list used by both opposing derivations rejects all negative atoms. -/
theorem negative_absent_join (h : a ⊓ b = ⊥) {W : D} (y : W ⟶ (b : D))
    (p q : W ⟶ K.algebra.carrier) :
    prod.lift (y ≫ b.arrow)
        (prod.lift (p ≫ mapLabels K L a.arrow) (q ≫ mapLabels K L a.arrow) ≫ L.append) ≫
      L.membership E = Two.constant W false := by
  rw [L.membership_append, negative_absent_general E a b L K h y p,
    negative_absent_general E a b L K h y q]
  exact bot_sup_eq _

end DisjointLabels

variable {V X : D} (F : NullaryPresentations V)
variable (L : StableListAlgebra X) (E : DecidableVariables X)

/-- The atom assignment at an internal list is the membership test for that list. -/
def atomAssignment :
    constantFamily L.algebra.carrier X ⟶ constantFamily L.algebra.carrier (Two D) :=
  parameterHom ((prod.braiding L.algebra.carrier X).hom ≫ L.membership E)

local notation "S" => F.syntaxData X
local notation "eval" => ParameterizedBooleanValuation.evaluate S L.algebra.carrier (atomAssignment L E)

theorem atom_value {W : D} (l : W ⟶ L.algebra.carrier) (x : W ⟶ X) :
    eval l (x ≫ NullaryInterpretation.atomFormula S) = prod.lift x l ≫ L.membership E := by
  rw [ParameterizedBooleanValuation.evaluate_atom]
  rw [atomAssignment, parameterHom_value, ← Category.assoc]
  simp [prod.braiding, prod.comp_lift]

theorem logical_axioms_value {W : D} (l : W ⟶ L.algebra.carrier) (i : W ⟶ (S).logicalParameters) :
    eval l (i ≫ (S).logicalAxioms) = Two.constant W true :=
  ParameterizedBooleanValuation.logical_axioms_value _ _ _ _ _

/-- Both the syntax and the sentence inclusion in this valuation belong to the
actual first-order presentation on the atom object. -/
def sentenceValue : L.algebra.carrier ⨯ (S).sentenceObject ⟶ Two D :=
  prod.map (𝟙 _) (S).sentenceInclusion ≫
    ParameterizedBooleanValuation.value S L.algebra.carrier (atomAssignment L E)

theorem evaluate_sentence {W : D} (l : W ⟶ L.algebra.carrier) (s : W ⟶ (S).sentenceObject) :
    prod.lift l s ≫ sentenceValue F L E = eval l (s ≫ (S).sentenceInclusion) := by
  simp [sentenceValue, ParameterizedBooleanValuation.evaluate, ← Category.assoc]

theorem sentence_negation {W : D} (l : W ⟶ L.algebra.carrier) (s : W ⟶ (S).sentenceObject) :
    prod.lift l (s ≫ (S).sentenceNegation) ≫ sentenceValue F L E =
      Two.unary Bool.not (prod.lift l s ≫ sentenceValue F L E) := by
  rw [evaluate_sentence, evaluate_sentence, Category.assoc, (S).sentenceNegation_inclusion,
    ← Category.assoc, ParameterizedBooleanValuation.evaluate_negation]

variable (a b : Subobject X)

/-- The conclusion is the sentence pullback of the proof algebra for the signed
axiom subobject itself. No consistency assumption is made on the theory. -/
abbrev signedConclusion :=
  FirstOrderReflection.conclusion (F.presentation X).proofs (SignedFirstOrder.axioms F a b)

/-- A common finite-list valuation of the conclusions of any two sentence
derivations, chosen locally if necessary, implies consistency of the generated
signed theory. The existence of these lists is a hypothesis of this lemma. -/
theorem signed_consistent_of_local_supports
    (common : ∀ {W : D} (p q : W ⟶ pullback
        ((F.presentation X).proofs (SignedFirstOrder.axioms F a b)).a.hom (S).sentenceInclusion),
      ∃ (Z : D) (e : Z ⟶ W) (_ : IsRegularEpi e) (l : Z ⟶ L.algebra.carrier),
        prod.lift l (e ≫ p ≫ signedConclusion F a b) ≫ sentenceValue F L E = Two.constant Z true ∧
        prod.lift l (e ≫ q ≫ signedConclusion F a b) ≫ sentenceValue F L E = Two.constant Z true) :
    (F.presentation X).Consistent (SignedFirstOrder.theory F a b).val :=
  image_consistent_of_local_valuations (signedConclusion F a b) (S).sentenceNegation
    (sentenceValue F L E) (sentence_negation F L E) common

end CategoricalEssentialIncompleteness.V46.FiniteSupportConsistency
