/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ArithmeticWordDerivationFamily
public import CategoricalEssentialIncompleteness.V46ArithmeticIndexedProvabilityModels

/-! # The conclusion program for the arithmetic word derivation family

The equivalence with the predicate category presents the chosen family of
proofs by one predicate. The program representing its conclusion returns
the parameter and the printed sentence word. Its range on each numeral
fiber agrees in PA with the image of its individual conclusion. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.Limits
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.ArithmeticWordConclusion
open SyntacticPredicates SyntacticLists ArithmeticWordAxiomFibers ArithmeticWordDerivationFamily
open KleeneEquational KleeneEquational.PrimeCoordinates
local notation "J" => realization 𝗣𝗔
local notation "I" => predicateEquivalence 𝗣𝗔
local notation "K" => CategoryTheory.Equivalence.inverse (predicateEquivalence 𝗣𝗔)
local notation "Sp" => ArithmeticWordSentences.predicate
local notation "S" => ArithmeticWordSentences.object
local notation "E" => ArithmeticIndexedAxioms.parameter
variable (G : 𝚺₁.Semisentence 3)

abbrev familyProof := pullback (algebra G).a.hom (prod.map (𝟙 (E)) sentenceInclusion)
abbrev proofs := (K).obj (familyProof G)
def proofIso : (J).obj (proofs G) ≅ familyProof G := (I).counitIso.app _

def targetIso : Iso (C := PredicateCategory 𝗣𝗔) ((K).obj ((E) ⨯ (S))) productPredicate :=
  ((K).mapIso productIso.symm) ≪≫ (I).unitIso.symm.app _

def conclusion : @Quiver.Hom (PredicateCategory 𝗣𝗔) _ (proofs G) productPredicate :=
  (K).map (sentenceConclusion G) ≫ targetIso.hom

theorem realization_conclusion : (J).map (conclusion G) =
    (proofIso G).hom ≫ sentenceConclusion G ≫ productIso.inv := by
  let f := sentenceConclusion G ≫ productIso.inv
  change (I).functor.map ((I).inverse.map (sentenceConclusion G) ≫
    (I).inverse.map productIso.inv ≫ (I).unitIso.inv.app _) = _
  rw [← Functor.map_comp_assoc, Functor.map_comp, ← (I).counit_app_functor]
  exact (I).counit_naturality f

abbrev fiberProof (e : ℕ) := pullback (individual G e).a.hom sentenceInclusion
def fiberConclusion (e : ℕ) : @Quiver.Hom (PredicateCategory 𝗣𝗔) _ ((K).obj (fiberProof G e)) (Sp) :=
  (K).map (individualConclusion G e) ≫ (I).unitIso.inv.app _

private theorem numeral_natural (e : ℕ) : (K).map (ArithmeticIndexedFibers.fiberMap e (S)) ≫ targetIso.hom =
    (I).unitIso.inv.app (Sp) ≫ numeralPair e := by
  calc
    _ = (K).map ((J).map (numeralPair e)) ≫ (I).unitIso.inv.app productPredicate := by
      rw [← numeralPair_realized e, Functor.map_comp]
      simp only [targetIso,Iso.trans_hom,Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, Category.assoc,
        ← Functor.map_comp_assoc, Iso.hom_inv_id, Category.comp_id]
    _ = _ := (I).unitIso.inv.naturality (numeralPair e)

theorem fiber_square (e : ℕ) : IsPullback ((K).map (sentenceMap G e)) (fiberConclusion G e)
    (conclusion G) (numeralPair e) := by
  apply ((sentence_square G e).map (K)).of_iso (Iso.refl _) (Iso.refl _)
    ((I).unitIso.symm.app (Sp)) targetIso
  · simp
  · simp [fiberConclusion]
  · simp [conclusion]
  · exact numeral_natural e

def conclusionIndex : ℕ := EquationalParameters.program (chosenGraph 𝗣𝗔 (conclusion G)).graph

theorem represents_conclusion (agree : 𝗣𝗔 ⊢ ChosenTrace.agreement G) :
    𝗣𝗔 ⊢ uniformSentence (KleeneComputation.programSection G (conclusionIndex G))
      (chosenGraph 𝗣𝗔 (conclusion G)).graph :=
  ChosenTrace.realization G agree _ (chosenGraph 𝗣𝗔 (conclusion G)).functional

def provability : 𝚺₁.Semisentence 2 :=
  let P := ExponentialPairing.graph
  let a := conclusionIndex G
  .mkSigma “e z. ∃ p w, !P.val w e z ∧ !G.val !!a p w”

def individualProvability (e : ℕ) : Carrier := imageCarrier (chosenGraph 𝗣𝗔 (fiberConclusion G e)).graph

section Models
variable (agree : 𝗣𝗔 ⊢ ChosenTrace.agreement G)
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

include agree in
theorem graph_at (p w : M) : G.val.Evalb ![(conclusionIndex G : M),p,w] ↔
    (chosenGraph 𝗣𝗔 (conclusion G)).graph.val.Evalb ![p,w] :=
  (ChosenTrace.agreement_at G agree _ p w).trans
    (EquationalParameters.program_eval _ (chosenGraph 𝗣𝗔 (conclusion G)).functional p w)

include agree in
theorem domain (p : M) : (∃ w : M, G.val.Evalb ![(conclusionIndex G : M),p,w]) ↔ (proofs G).val.Evalb ![p] := by
  let f := chosenGraph 𝗣𝗔 (conclusion G)
  constructor
  · rintro ⟨w,h⟩
    exact (f.support_model M p w ((graph_at G agree p w).mp h)).1
  · intro h
    obtain ⟨w,hw,_⟩ := f.total_model M p h
    exact ⟨w,(graph_at G agree p w).mpr hw⟩

include agree in
theorem projections {p w : M} (hw : G.val.Evalb ![(conclusionIndex G : M),p,w]) :
    ∃ e z : M, ExponentialPairing.firstGraph.val.Evalb ![w,e] ∧
      ExponentialPairing.secondGraph.val.Evalb ![w,z] ∧ (Sp).val.Evalb ![z] := by
  have hs := ((chosenGraph 𝗣𝗔 (conclusion G)).support_model M p w ((graph_at G agree p w).mp hw)).2
  obtain ⟨e,z,he,_,hz⟩ := (ExponentialProducts.carrier_eval _ _ w).mp hs
  let h := (ExponentialPairing.graph_iff_projections w e z).mp ((ExponentialPairing.graph_eval w e z).mpr he)
  exact ⟨e,z,h.1,h.2,hz⟩

include agree in
theorem image_points (e z : M) : (provability G).val.Evalb ![e,z] ↔
    ∃ p : Obj 𝗣𝗔 M (proofs G), ((F 𝗣𝗔 M).map (conclusion G) p).val = ExponentialPairing.code e z := by
  have h : (provability G).val.Evalb ![e,z] ↔
      (imageCarrier (chosenGraph 𝗣𝗔 (conclusion G)).graph).val.Evalb ![ExponentialPairing.code e z] := by
    simp [provability,imageCarrier,numeral_eq_natCast_app,graph_at G agree]
  exact h.trans (SyntacticGeneratedAxioms.imageCarrier_points 𝗣𝗔 M _ _)

theorem product_at (e z : M) :
    productPredicate.val.Evalb ![ExponentialPairing.code e z] ↔ (Sp).val.Evalb ![z] := by
  constructor
  · intro h
    obtain ⟨a, b, equal, _, hb⟩ := (ExponentialProducts.carrier_eval _ _ _).mp h
    obtain ⟨rfl, rfl⟩ := ExponentialPairing.code_injective equal
    exact hb
  · intro hz
    exact (ExponentialProducts.carrier_eval _ _ _).mpr
      ⟨e, z, rfl, NamedArithmeticSignature.variables_eval e, hz⟩

include agree in
theorem provability_sentence (e z : M) (h : (provability G).val.Evalb ![e,z]) : (Sp).val.Evalb ![z] := by
  obtain ⟨p,hp⟩ := (image_points G agree e z).mp h
  have hs := ((F 𝗣𝗔 M).map (conclusion G) p).property
  rw [hp] at hs
  exact (product_at e z).mp hs

include agree in
theorem numeral_iff (e : ℕ) (z : M) : (provability G).val.Evalb ![(e : M),z] ↔
    (individualProvability G e).val.Evalb ![z] := by
  rw [image_points G agree, individualProvability, SyntacticGeneratedAxioms.imageCarrier_points]
  have atSentence (s : Obj 𝗣𝗔 M (Sp)) := ArithmeticIndexedProvability.range_pullback_point
    (F 𝗣𝗔 M) _ _ _ _ (fiber_square G e) s
  constructor
  · rintro ⟨p,hp⟩
    let s : Obj 𝗣𝗔 M (Sp) := ⟨z,provability_sentence G agree (e : M) z
      ((image_points G agree (e : M) z).mpr ⟨p,hp⟩)⟩
    obtain ⟨q,hq⟩ := (atSentence s).mp ⟨p,Subtype.ext (hp.trans (numeralPair_value M e s).symm)⟩
    exact ⟨q,congrArg Subtype.val hq⟩
  · rintro ⟨q,hq⟩
    let s := (F 𝗣𝗔 M).map (fiberConclusion G e) q
    obtain ⟨p,hp⟩ := (atSentence s).mpr ⟨q,rfl⟩
    exact ⟨p,(congrArg Subtype.val hp).trans ((numeralPair_value M e s).trans (congrArg (ExponentialPairing.code (e : M)) hq))⟩

end Models

def domainLaw : ArithmeticSentence :=
  let D := proofs G
  “∀ p, (∃ w, !G.val !!(conclusionIndex G) p w) ↔ !D.val p”

theorem domain_PA (agree : 𝗣𝗔 ⊢ ChosenTrace.agreement G) : 𝗣𝗔 ⊢ domainLaw G := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simpa [models_iff, domainLaw, numeral_eq_natCast_app] using domain G agree (M := M)

theorem support_PA (agree : 𝗣𝗔 ⊢ ChosenTrace.agreement G) :
    𝗣𝗔 ⊢ supportSentence (proofs G) productPredicate
      (KleeneComputation.programSection G (conclusionIndex G)) := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff, supportSentence_eval]
  intro p w h
  apply (chosenGraph 𝗣𝗔 (conclusion G)).support_model M p w
  apply (graph_at G agree p w).mp
  simpa [KleeneComputation.programSection, numeral_eq_natCast_app] using h

def productSentence : ArithmeticSentence :=
  let Pair := ExponentialPairing.graph
  “∀ e z w, !Pair.val w e z → (!productPredicate.val w ↔ !(Sp).val z)”

theorem productSentence_PA : 𝗣𝗔 ⊢ productSentence := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have h (e z w : M) (hw : ExponentialPairing.graph.val.Evalb ![w,e,z]) :
      productPredicate.val.Evalb ![w] ↔ (Sp).val.Evalb ![z] := by
    rw [(ExponentialPairing.graph_eval w e z).mp hw]
    exact product_at e z
  simpa [models_iff, productSentence] using h

theorem individual_range_PA (e : ℕ) :
    𝗣𝗔 ⊢ inclusionSentence (individualProvability G e) (Sp) := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff, inclusionSentence_eval]
  intro z hz
  obtain ⟨q, rfl⟩ := (SyntacticGeneratedAxioms.imageCarrier_points 𝗣𝗔 M (fiberConclusion G e) z).mp hz
  exact ((F 𝗣𝗔 M).map (fiberConclusion G e) q).property

def rangeSentence : ArithmeticSentence :=
  let P := provability G
  “∀ u z, !P.val u z → !(Sp).val z”

theorem rangeSentence_PA (agree : 𝗣𝗔 ⊢ ChosenTrace.agreement G) : 𝗣𝗔 ⊢ rangeSentence G := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simpa [models_iff,rangeSentence] using provability_sentence G agree (M := M)

def fiberLaw (e : ℕ) : ArithmeticSentence :=
  let P := provability G
  let Q := individualProvability G e
  “∀ z, !P.val !!(e) z ↔ !Q.val z”

theorem numeral_PA (agree : 𝗣𝗔 ⊢ ChosenTrace.agreement G) (e : ℕ) : 𝗣𝗔 ⊢ fiberLaw G e := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simpa [models_iff,fiberLaw,numeral_eq_natCast_app] using numeral_iff G agree (M := M) e

def provabilityAtNumeral (e : ℕ) : Carrier :=
  let P := provability G
  .mkSigma “z. !P.val !!(e) z”

@[simp] theorem provabilityAtNumeral_eval {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (e : ℕ) (z : M) :
    (provabilityAtNumeral G e).val.Evalb ![z] ↔ (provability G).val.Evalb ![(e : M),z] := by
  simp [provabilityAtNumeral, numeral_eq_natCast_app]

theorem numeral_range_PA (agree : 𝗣𝗔 ⊢ ChosenTrace.agreement G) (e : ℕ) :
    𝗣𝗔 ⊢ inclusionSentence (provabilityAtNumeral G e) (Sp) := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff, inclusionSentence_eval]
  exact fun z hz => provability_sentence G agree (e : M) z ((provabilityAtNumeral_eval G e z).mp hz)

/-- The two predicate inclusions over the sentence object factor through each
other. Each factor has the partial identity of its source as its graph. -/
theorem numeral_factorizations (agree : 𝗣𝗔 ⊢ ChosenTrace.agreement G) (e : ℕ) :
    let U := provabilityAtNumeral G e
    let V := individualProvability G e
    let i := representedArrow 𝗣𝗔 (GraphMorphism.inclusion (numeral_range_PA G agree e))
    let j := representedArrow 𝗣𝗔 (GraphMorphism.inclusion (individual_range_PA G e))
    ∃ (f : GraphMorphism 𝗣𝗔 U V) (g : GraphMorphism 𝗣𝗔 V U),
      f.graph = GraphMorphism.identityGraph U ∧ g.graph = GraphMorphism.identityGraph V ∧
        representedArrow 𝗣𝗔 f ≫ j = i ∧ representedArrow 𝗣𝗔 g ≫ i = j := by
  have forward : 𝗣𝗔 ⊢ inclusionSentence (provabilityAtNumeral G e) (individualProvability G e) := by
    apply complete.{0} 𝗣𝗔
    intro M _ _
    rw [models_iff, inclusionSentence_eval]
    exact fun z hz => (numeral_iff G agree e z).mp ((provabilityAtNumeral_eval G e z).mp hz)
  have backward : 𝗣𝗔 ⊢ inclusionSentence (individualProvability G e) (provabilityAtNumeral G e) := by
    apply complete.{0} 𝗣𝗔
    intro M _ _
    rw [models_iff, inclusionSentence_eval]
    exact fun z hz => (provabilityAtNumeral_eval G e z).mpr ((numeral_iff G agree e z).mpr hz)
  refine ⟨GraphMorphism.inclusion forward, GraphMorphism.inclusion backward, rfl, rfl, ?_, ?_⟩
  all_goals
    apply PredicateInterpretation.jointly_faithful 𝗣𝗔
    intro M _ _
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    simp only [Functor.map_comp_apply, PredicateInterpretation.map_inclusion_val]

end CategoricalEssentialIncompleteness.V46.ArithmeticWordConclusion
