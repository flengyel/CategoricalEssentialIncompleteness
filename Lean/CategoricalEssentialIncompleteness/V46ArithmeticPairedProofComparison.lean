/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46NumericalPairedDerivations
public import CategoricalEssentialIncompleteness.V46NumericalArithmeticProofComparison
public import CategoricalEssentialIncompleteness.V46SentenceProofPullback

/-! # Numerical and interpreted paired derivations for a fixed axiom predicate

The two rule presentations use the same sentence inclusion and axiom predicate.
Restrict the isomorphism of their paired derivation carriers along the sentence
inclusion. In each presentation the restricted object stores its original tree code.
-/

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

abbrev numericalConclusion := NumericalDerivation.PairedCodes.conclusion R
abbrev syntacticConclusion := RecursiveCodes.conclusion 𝗣𝗔 Q

def fullIso : Num R ≅ (K).obj (RecursiveCodes.carrier 𝗣𝗔 Q) :=
  (NumericalDerivation.PairedCodes.iso R).symm ≪≫ ProofComparison.fullIso Γ ≪≫
    (K).mapIso (RecursiveCodes.wordIso 𝗣𝗔 Q)

@[reassoc] theorem full_conclusion : (fullIso Γ).hom ≫ (K).map (syntacticConclusion Γ) =
    numericalConclusion Γ ≫ formulaIso.hom := by
  simp only [fullIso,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,Category.assoc,
    ← Functor.map_comp,syntacticConclusion,RecursiveCodes.wordIso_conclusion]
  change (NumericalDerivation.PairedCodes.iso R).inv ≫
    ((ProofComparison.fullIso Γ).hom ≫ (K).map (ProofWords.formulaConclusion Γ)) = _
  rw [ProofComparison.full_conclusion]
  have h := congrArg (fun f => (NumericalDerivation.PairedCodes.iso R).inv ≫ f)
    (NumericalDerivation.PairedCodes.iso_conclusion R)
  simpa only [← Category.assoc,Iso.inv_hom_id,Category.id_comp] using
    (congrArg (· ≫ formulaIso.hom) h.symm)

abbrev numericalPullback := pullback (numericalConclusion Γ) numericalSyntax.sentenceInclusion
abbrev syntacticDomain := SyntacticSentenceImages.sentenceDomain 𝗣𝗔 (syntacticConclusion Γ) originalSyntax.sentenceInclusion

def projection : numericalPullback Γ ⟶ Num R :=
  pullback.fst (numericalConclusion Γ) numericalSyntax.sentenceInclusion

instance : Mono (projection Γ) := by dsimp [projection]; infer_instance

def sentenceObject : NumericalTuples.Object :=
  UnaryImage.object (C := NumericalDerivation.PairedCodes.predicate R) (projection Γ)

def numericalSentenceConclusion : sentenceObject Γ ⟶ numericalSyntax.sentenceObject :=
  (UnaryImage.iso (C := NumericalDerivation.PairedCodes.predicate R) (projection Γ)).inv ≫
    pullback.snd (numericalConclusion Γ) numericalSyntax.sentenceInclusion

abbrev syntacticSentenceConclusion :=
  SyntacticSentenceImages.proofConclusion 𝗣𝗔 (syntacticConclusion Γ) originalSyntax.sentenceInclusion

def pullbackIso : numericalPullback Γ ≅
    (K).obj (pullback (syntacticConclusion Γ) originalSyntax.sentenceInclusion) :=
  pullbackComparison _ _ _ _ (fullIso Γ) sentenceIso formulaIso (full_conclusion Γ).symm sentence_inclusion.symm

def rho : sentenceObject Γ ≅ (K).obj (syntacticDomain Γ) :=
  (UnaryImage.iso (C := NumericalDerivation.PairedCodes.predicate R) (projection Γ)).symm ≪≫
    pullbackIso Γ ≪≫ ((K).mapIso (SyntacticSentenceImages.proofPullbackIso 𝗣𝗔 (syntacticConclusion Γ)
      originalSyntax.sentenceInclusion)).symm

@[reassoc] theorem rho_conclusion : (rho Γ).hom ≫ (K).map (syntacticSentenceConclusion Γ) =
    numericalSentenceConclusion Γ ≫ sentenceIso.hom := by
  have h := SyntacticSentenceImages.proofPullbackIso_snd 𝗣𝗔 (syntacticConclusion Γ) originalSyntax.sentenceInclusion
  have hs := congrArg (fun f => (SyntacticSentenceImages.proofPullbackIso 𝗣𝗔 (syntacticConclusion Γ)
      originalSyntax.sentenceInclusion).inv ≫ f) h.symm
  simp only [← Category.assoc,Iso.inv_hom_id,Category.id_comp] at hs
  simp only [rho,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_inv,Category.assoc,
    ← Functor.map_comp,syntacticSentenceConclusion,hs]
  change _ ≫ (pullbackIso Γ).hom ≫ (K).map (pullback.snd _ _) = _
  rw [show (pullbackIso Γ).hom ≫ (K).map (pullback.snd _ _) = _ from
    pullbackComparison_snd _ _ _ _ _ _ _ _ _]
  simp only [numericalSentenceConclusion,Category.assoc]

theorem forward_program : ∃ p : ℕ → Part ℕ, Partrec p ∧
    ∀ d : NumericalTuples.Point (sentenceObject Γ), p d.val = Part.some ((rho Γ).hom.toFun d).val :=
  (rho Γ).hom.represented

theorem backward_program : ∃ p : ℕ → Part ℕ, Partrec p ∧
    ∀ d : NumericalTuples.Point ((K).obj (syntacticDomain Γ)), p d.val = Part.some ((rho Γ).inv.toFun d).val :=
  (rho Γ).inv.represented

end CategoricalEssentialIncompleteness.V46.NumericalArithmetic.PairedProofComparison
