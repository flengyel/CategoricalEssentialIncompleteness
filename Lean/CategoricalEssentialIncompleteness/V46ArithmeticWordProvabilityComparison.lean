/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ArithmeticWordDerivationTranslation

/-! # The theorem predicate on the numeral fibers of the word conclusion

The two derivation morphisms identify the images of the individual
conclusions on corresponding sentences. The pullback over the numeral
then identifies this predicate with the range of the single conclusion
program, on every internal sentence in every PA model. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.Limits

namespace CategoricalEssentialIncompleteness.V46.ArithmeticWordProvabilityComparison
open NamedArithmeticSignature SyntacticPredicates SyntacticLists SyntaxLabelRecords
open KleeneEquational KleeneEquational.PrimeCoordinates KleeneComputation.SignedSearch
open ArithmeticWordDerivationTranslation
variable (G : 𝚺₁.Semisentence 3) (agree : 𝗣𝗔 ⊢ ChosenTrace.agreement G) (e : ℕ)
local notation "J" => realization 𝗣𝗔
local notation "I" => predicateEquivalence 𝗣𝗔
local notation "K" => CategoryTheory.Equivalence.inverse (predicateEquivalence 𝗣𝗔)
local notation "Ax" => ArithmeticIndexedPAEnumeration.axiomCodes
local notation "idx" => historyIndex (ArithmeticWordSelector.programOnWords G) e
local notation "Γ" => ArithmeticWordSelector.gamma G e
local notation "N" => ArithmeticIndexedAxioms.sentencePredicate
local notation "W" => ArithmeticWordSentences.predicate
local notation "σ" => ArithmeticWordSentences.sentenceIso
local notation "oldConclusion" => ArithmeticIndexedFibers.individualSentenceConclusion (Ax) (idx)
local notation "newConclusion" => ArithmeticWordConclusion.fiberConclusion G e

abbrev descend {X : TotalSplit 𝗣𝗔} {B : PredicateCategory 𝗣𝗔} (f : X ⟶ (J).obj B) :
    @Quiver.Hom (PredicateCategory 𝗣𝗔) _ ((K).obj X) B := (K).map f ≫ (I).unitIso.inv.app B

private theorem descend_square {X Y : TotalSplit 𝗣𝗔} {B C : PredicateCategory 𝗣𝗔}
    (m : X ⟶ Y) (f : X ⟶ (J).obj B) (g : Y ⟶ (J).obj C) (s : B ⟶ C)
    (h : m ≫ g = f ≫ (J).map s) : (K).map m ≫ descend g = descend f ≫ s := by
  change (K).map m ≫ (K).map g ≫ (I).unitIso.inv.app C = ((K).map f ≫ (I).unitIso.inv.app B) ≫ s
  rw [← Functor.map_comp_assoc,h,Functor.map_comp,Category.assoc,Category.assoc]
  exact congrArg (fun k => (K).map f ≫ k) ((I).unitIso.inv.naturality s)

private theorem descend_comp {X : TotalSplit 𝗣𝗔} {B C : PredicateCategory 𝗣𝗔}
    (f : X ⟶ (J).obj B) (g : B ⟶ C) : descend f ≫ g = descend (f ≫ (J).map g) := by
  change ((K).map f ≫ (I).unitIso.inv.app B) ≫ g =
    (K).map (f ≫ (J).map g) ≫ (I).unitIso.inv.app C
  rw [Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg (fun k => (K).map f ≫ k) ((I).unitIso.inv.naturality g).symm

def nativeProofIso : Iso (C := PredicateCategory 𝗣𝗔)
    ((K).obj (ArithmeticIndexedFibers.individualSentenceProof (Ax) (idx))) (ArithmeticLiteralModel.proofObject (Γ)) :=
  (K).mapIso (ArithmeticIndexedFibers.individual_oldGamma_sentenceIso (Ax) (idx)) ≪≫ (I).unitIso.symm.app _

theorem nativeProofIso_conclusion : (nativeProofIso G e).hom ≫ ArithmeticLiteralModel.conclusion (Γ) =
    descend (oldConclusion) := by
  calc
    _ = descend ((ArithmeticIndexedFibers.individual_oldGamma_sentenceIso (Ax) (idx)).hom ≫
        (J).map (ArithmeticLiteralModel.conclusion (Γ))) := descend_comp _ _
    _ = _ := congrArg (fun f => descend f)
      (ArithmeticIndexedFibers.individual_oldGamma_sentence_conclusion (Ax) (idx))

def nativeToWord : @Quiver.Hom (PredicateCategory 𝗣𝗔) _ (ArithmeticLiteralModel.proofObject (Γ))
    ((K).obj (ArithmeticWordConclusion.fiberProof G e)) :=
  (nativeProofIso G e).inv ≫ (K).map (forwardProof G agree e)

def wordToNative : @Quiver.Hom (PredicateCategory 𝗣𝗔) _ ((K).obj (ArithmeticWordConclusion.fiberProof G e))
    (ArithmeticLiteralModel.proofObject (Γ)) :=
  (K).map (backwardProof G agree e) ≫ (nativeProofIso G e).hom

theorem nativeToWord_conclusion : nativeToWord G agree e ≫ (newConclusion) =
    ArithmeticLiteralModel.conclusion (Γ) ≫ (σ).hom := by
  have h := descend_square _ _ _ (σ).hom (forward_conclusion G agree e)
  change ((nativeProofIso G e).inv ≫ (K).map _) ≫ descend _ = _
  rw [Category.assoc,h,← nativeProofIso_conclusion,← Category.assoc,
    Iso.inv_hom_id_assoc]

theorem wordToNative_conclusion : wordToNative G agree e ≫ ArithmeticLiteralModel.conclusion (Γ) =
    (newConclusion) ≫ (σ).inv := by
  change ((K).map _ ≫ (nativeProofIso G e).hom) ≫ _ = _
  rw [Category.assoc,nativeProofIso_conclusion]
  exact descend_square _ _ _ (σ).inv (backward_conclusion G agree e)

private theorem image_map {C : Type*} [Category C] (H : C ⥤ Type) {P Q B D : C}
    (m : P ⟶ Q) (c : P ⟶ B) (d : Q ⟶ D) (s : B ⟶ D) (h : m ≫ d = c ≫ s)
    (x : H.obj B) : (∃ p : H.obj P, H.map c p = x) → ∃ q : H.obj Q, H.map d q = H.map s x := by
  rintro ⟨p,rfl⟩
  exact ⟨H.map m p,by rw [← Functor.map_comp_apply,h,Functor.map_comp_apply]⟩

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local notation "H" => F 𝗣𝗔 M

include agree in
theorem sentence_fiber (x : Obj 𝗣𝗔 M (N)) :
    (ArithmeticWordConclusion.provability G).val.Evalb ![(e : M),fromPolynomialWord bound x.val] ↔
      (theoremCarrier (Γ)).val.Evalb ![x.val] := by
  let y := (H).map (σ).hom x
  have hy : y.val = fromPolynomialWord bound x.val := ArithmeticWordSentences.write_value M x
  rw [ArithmeticWordConclusion.numeral_iff G agree,ArithmeticWordConclusion.individualProvability,
    SyntacticGeneratedAxioms.imageCarrier_points,ArithmeticLiteralModel.theorem_iff_image M (Γ) x]
  constructor
  · rintro ⟨q,hq⟩
    have h := image_map (H) _ _ _ _ (wordToNative_conclusion G agree e) y
      ⟨q,Subtype.ext (hq.trans hy.symm)⟩
    have hx : (H).map (σ).inv y = x := by
      change (H).map (σ).inv ((H).map (σ).hom x) = x
      rw [← Functor.map_comp_apply,Iso.hom_inv_id,Functor.map_id_apply]
    rwa [hx] at h
  · intro hp
    obtain ⟨q,hq⟩ := image_map (H) _ _ _ _ (nativeToWord_conclusion G agree e) x hp
    exact ⟨q,(congrArg Subtype.val hq).trans hy⟩

end Models

/-- The search domain in formula coordinates. Sentencehood restricts the
word conversion to the object on which its two directions are inverse. -/
def formulaProvability : 𝚺₁.Semisentence 2 :=
  let P := ArithmeticWordConclusion.provability G
  let Wf := fromWordGraph bound
  .mkSigma “e x. !(N).val x ∧ ∃ z, !Wf.val z x ∧ !P.val e z”

theorem formulaProvability_eval {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (u w : M) :
    (formulaProvability G).val.Evalb ![u,w] ↔ (N).val.Evalb ![w] ∧
      (ArithmeticWordConclusion.provability G).val.Evalb ![u,fromPolynomialWord bound w] := by
  simp [formulaProvability]

include agree in
theorem numeral_iff {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (w : M) :
    (formulaProvability G).val.Evalb ![(e : M),w] ↔ (theoremCarrier (Γ)).val.Evalb ![w] := by
  rw [formulaProvability_eval]
  constructor
  · rintro ⟨hs,hp⟩
    exact (sentence_fiber G agree e ⟨w,hs⟩).mp hp
  · intro hp
    have hs := ((SyntacticGeneratedAxioms.theoremCarrier_model 𝗣𝗔 variableSymbols functionSymbols
      relationSymbols bound M (Γ) w).mp ((SyntacticGeneratedAxioms.literalTheoremCarrier_model 𝗣𝗔
      variableSymbols functionSymbols relationSymbols bound M (Γ) w).mp hp)).1
    exact ⟨hs,(sentence_fiber G agree e ⟨w,hs⟩).mpr hp⟩

def formulaFiberLaw (e : ℕ) : ArithmeticSentence :=
  let P := formulaProvability G
  let Q := theoremCarrier (ArithmeticWordSelector.gamma G e)
  “∀ x, !P.val !!(e) x ↔ !Q.val x”

include agree in
theorem formulaFiber_PA : 𝗣𝗔 ⊢ formulaFiberLaw G e := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simpa [models_iff,formulaFiberLaw,numeral_eq_natCast_app] using numeral_iff G agree e (M := M)

end CategoricalEssentialIncompleteness.V46.ArithmeticWordProvabilityComparison
