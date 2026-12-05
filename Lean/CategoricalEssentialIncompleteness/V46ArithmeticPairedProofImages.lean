/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ArithmeticPairedProofComparison

/-! # The fixed image and canonical interpretation of paired sentence derivations -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open CategoryTheory CategoryTheory.Limits
open CategoricalEssentialIncompleteness.V46.SyntacticPredicates
namespace CategoricalEssentialIncompleteness.V46.NumericalArithmetic.PairedProofComparison

open Coordinates RuleParameters SyntacticDerivation
local notation "K" => numericalInterpretation
local notation "Num" => NumericalDerivation.PairedCodes.object
variable (Γ : Carrier)
local notation "R" => Rules.rules Γ
local notation "Q" => Rules.originalRules Γ

/-- Changing the proof presentation commutes with restriction along the sentence inclusion. -/
def changeProofs {X Y J S : NumericalTuples.Object} (c : X ⟶ J) (d : Y ⟶ J) (j : S ⟶ J)
    (e : X ≅ Y) (h : e.hom ≫ d = c) : pullback c j ≅ pullback d j :=
  asIso (pullback.map c j d j e.hom (𝟙 S) (𝟙 J) (by simpa only [Category.comp_id] using h.symm) (by simp))

@[reassoc] theorem changeProofs_snd {X Y J S : NumericalTuples.Object} (c : X ⟶ J) (d : Y ⟶ J) (j : S ⟶ J)
    (e : X ≅ Y) (h : e.hom ≫ d = c) :
    (changeProofs c d j e h).hom ≫ pullback.snd d j = pullback.snd c j := by
  simp [changeProofs]

def wordPullbackIso : SentenceProofCodes.chosenPullback Γ ≅ numericalPullback Γ :=
  changeProofs (SentenceProofCodes.allConclusion Γ) (numericalConclusion Γ) numericalSyntax.sentenceInclusion
    (NumericalDerivation.PairedCodes.iso R) (NumericalDerivation.PairedCodes.iso_conclusion R)

def wordSentenceIso : SentenceProofCodes.object Γ ≅ sentenceObject Γ :=
  (SentenceProofCodes.pullbackIso Γ).symm ≪≫ wordPullbackIso Γ ≪≫
    UnaryImage.iso (C := NumericalDerivation.PairedCodes.predicate R) (projection Γ)

@[reassoc] theorem wordSentenceIso_conclusion :
    (wordSentenceIso Γ).hom ≫ numericalSentenceConclusion Γ = SentenceProofCodes.conclusion Γ := by
  simp only [wordSentenceIso,Iso.trans_hom,Iso.symm_hom,numericalSentenceConclusion,Category.assoc,
    Iso.hom_inv_id_assoc,wordPullbackIso,changeProofs_snd,
    SentenceProofCodes.conclusion]

def conclusion := numericalSentenceConclusion Γ ≫ literalSentence

@[reassoc] theorem word_conclusion : (wordSentenceIso Γ).hom ≫ conclusion Γ = ProofComparison.conclusion Γ := by
  rw [conclusion,← Category.assoc,wordSentenceIso_conclusion]
  rfl

def transportImage {X Y Z : NumericalTuples.Object} (e : X ≅ Y) {c : X ⟶ Z} {d : Y ⟶ Z}
    (h : e.hom ≫ d = c) (m : StrongEpiMonoFactorisation c) : StrongEpiMonoFactorisation d where
  I := m.I
  e := e.inv ≫ m.e
  m := m.m
  fac := by rw [Category.assoc,m.fac,← h,Iso.inv_hom_id_assoc]
  e_strong_epi := by infer_instance

/-- The sentence conclusions of the paired codes have the fixed theorem predicate as their image. -/
def imageFactorisation : StrongEpiMonoFactorisation (conclusion Γ) :=
  transportImage (wordSentenceIso Γ) (word_conclusion Γ) (ProofComparison.imageFactorisation Γ)

theorem image_inclusion : (imageFactorisation Γ).m = ProofImage.inclusion Γ := rfl

def isImage : IsImage (imageFactorisation Γ).toMonoFactorisation :=
  (imageFactorisation Γ).toMonoIsImage

private theorem conclusion_fiber {X Y Z : NumericalTuples.Object} (e : X ≅ Y) (c : X ⟶ Z) (d : Y ⟶ Z)
    (h : e.hom ≫ d = c) (s : NumericalTuples.Point Z) :
    (∃ p : NumericalTuples.Point Y, d.toFun p = s) ↔ ∃ p : NumericalTuples.Point X, c.toFun p = s := by
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨e.inv.toFun p,?_⟩
    have hi := congrArg (fun f => f.toFun p) e.inv_hom_id
    have hc := congrArg (fun f => f.toFun (e.inv.toFun p)) h
    exact hc.symm.trans ((congrArg d.toFun hi).trans hp)
  · rintro ⟨p,hp⟩
    exact ⟨e.hom.toFun p,(congrArg (fun f => f.toFun p) h).trans hp⟩

theorem fixed_provability (s : NumericalTuples.Point ProofImage.sentenceObject) :
    (∃ p : NumericalTuples.Point (sentenceObject Γ), (conclusion Γ).toFun p = s) ↔
      (ArithmeticLiteralModel.theoremPredicate Γ).val.Evalb (M := ℕ) ![s.val] :=
  (conclusion_fiber (wordSentenceIso Γ) (ProofComparison.conclusion Γ) (conclusion Γ) (word_conclusion Γ) s).trans
    (ProofComparison.fixed_provability Γ s)

def canonicalRho : NumericalUnderlying.functor.obj (sentenceObject Γ) ≅
    PredicateInterpretation.CanonicalDomain 𝗣𝗔 ℕ ((realization 𝗣𝗔).obj (syntacticDomain Γ)) :=
  NumericalUnderlying.functor.mapIso (rho Γ) ≪≫ canonicalComparison.app (syntacticDomain Γ)

private theorem canonicalForward {C : PredicateCategory 𝗧𝗔} {D : PredicateCategory 𝗣𝗔}
    (e : NumericalCoordinates.predicateObject C ≅ (K).obj D) :
    ∃ r : ℕ → Part ℕ, Partrec r ∧ ∀ p : NumericalTuples.Point (NumericalCoordinates.predicateObject C),
      r p.val = Part.some (canonicalComparison.hom.app D (e.hom.toFun p)).val.val := by
  refine ⟨e.hom.program,e.hom.program_partrec,fun p => ?_⟩
  exact (e.hom.program_apply p).trans (congrArg Part.some (canonicalComparison_value D (e.hom.toFun p)).symm)

private theorem canonicalBackward {C : PredicateCategory 𝗧𝗔} {D : PredicateCategory 𝗣𝗔}
    (e : NumericalCoordinates.predicateObject C ≅ (K).obj D) :
    ∃ r : ℕ → Part ℕ, Partrec r ∧ ∀ p : PredicateInterpretation.CanonicalDomain 𝗣𝗔 ℕ ((realization 𝗣𝗔).obj D),
      r p.val.val = Part.some (e.inv.toFun (canonicalComparison.inv.app D p)).val := by
  refine ⟨e.inv.program,e.inv.program_partrec,fun p => ?_⟩
  exact (congrArg e.inv.program (canonicalComparison_inverse_value D p).symm).trans
    (e.inv.program_apply (canonicalComparison.inv.app D p))

theorem canonical_forward_program :
    ∃ r : ℕ → Part ℕ, Partrec r ∧ ∀ p : NumericalTuples.Point (sentenceObject Γ),
      r p.val = Part.some ((canonicalRho Γ).hom p).val.val :=
  canonicalForward (C := CodedMaps.imagePredicate (projection Γ)) (D := syntacticDomain Γ) (rho Γ)

theorem canonical_backward_program :
    ∃ r : ℕ → Part ℕ, Partrec r ∧ ∀ p : PredicateInterpretation.CanonicalDomain 𝗣𝗔 ℕ
      ((realization 𝗣𝗔).obj (syntacticDomain Γ)), r p.val.val = Part.some ((canonicalRho Γ).inv p).val :=
  canonicalBackward (C := CodedMaps.imagePredicate (projection Γ)) (D := syntacticDomain Γ) (rho Γ)

private theorem mapCanonical {X Y : NumericalTuples.Object} {A B : PredicateCategory 𝗣𝗔}
    (i : X ≅ (K).obj A) (j : Y ≅ (K).obj B) (f : X ⟶ Y) (g : A ⟶ B)
    (h : i.hom ≫ (K).map g = f ≫ j.hom) (p : NumericalTuples.Point X) :
    canonicalComparison.hom.app B (j.hom.toFun (f.toFun p)) =
    (PredicateInterpretation.canonicalDomainFunctor 𝗣𝗔 ℕ).map ((realization 𝗣𝗔).map g)
      (canonicalComparison.hom.app A (i.hom.toFun p)) :=
  (congrArg (canonicalComparison.hom.app B) (congrArg (fun w => w.toFun p) h)).symm.trans
    (canonicalComparison_natural g (i.hom.toFun p))

theorem canonical_conclusion (p : NumericalTuples.Point (sentenceObject Γ)) :
    canonicalComparison.hom.app originalSyntax.sentenceObject
      (sentenceIso.hom.toFun ((numericalSentenceConclusion Γ).toFun p)) =
    (PredicateInterpretation.canonicalDomainFunctor 𝗣𝗔 ℕ).map
      ((realization 𝗣𝗔).map (syntacticSentenceConclusion Γ)) ((canonicalRho Γ).hom p) :=
  mapCanonical (rho Γ) sentenceIso (numericalSentenceConclusion Γ) (syntacticSentenceConclusion Γ) (rho_conclusion Γ) p

end CategoricalEssentialIncompleteness.V46.NumericalArithmetic.PairedProofComparison
