/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46EquationalWordComparison
public import CategoricalEssentialIncompleteness.V46ForkTupleEvaluation

/-! # The range of the conclusion morphism in the normalized splitting

On a formal numerical type a morphism is represented by its program on the
number object. The range is therefore represented by the range of this
program. Transport along the splitting equivalence identifies the range of
the sentence conclusion and its inverse image under negation. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.RestrictionCategory
open FailureOfComposition.TypedProgramCategory
open CategoricalEssentialIncompleteness.LocalConnectedness

namespace CategoricalEssentialIncompleteness.V46.EquationalSentenceNormalization
open SyntacticPredicates KleeneEquational KleeneEquational.PrimeCoordinates
open KleeneComputation.DiagonalProofBounds

instance normalizedRanges (T : ArithmeticTheory) [𝗣𝗔 ⪯ T] : Ranges (PrintedObjectCoding.NormalizedCategory T) where
  range {_ Y} f := (ProgramClasses.idempotentOrder T Y).symm (Ranges.range f.hom)
  receives f := InducedCategory.hom_ext (Ranges.receives f.hom)
  agreement f g h eq := InducedCategory.hom_ext
    (Ranges.agreement f.hom g.hom h.hom (congrArg (fun k => k.hom) eq))

local notation "F" => CategoryTheory.Equivalence.functor (PrintedSentenceMorphism.splitEquivalence 𝗣𝗔)
local notation "J" => realization 𝗣𝗔
local notation "S" => ArithmeticWordSentences.sentence

theorem preserves_restrictions : PreservesRestriction (F) :=
  PreservesRestriction.splitFunctor_rst («F» := PrintedObjectCoding.comparison 𝗣𝗔)
    (PrintedObjectCoding.preserves_restrictions 𝗣𝗔)

def idempotents (X : SplitObject (CodedProgramCategory 𝗣𝗔)) : Idem X ≃o Idem ((F).obj X) :=
  ForkTupleEvaluation.idemOrderIso (F) preserves_restrictions X

theorem transport_range {X Y : SplitObject (CodedProgramCategory 𝗣𝗔)} (f : X ⟶ Y) :
    idempotents Y (Ranges.range f) = Ranges.range ((F).map f) := by
  apply le_antisymm
  · obtain ⟨a, ha⟩ := (idempotents Y).surjective (Ranges.range ((F).map f))
    rw [← ha]
    apply (idempotents Y).monotone
    apply Ranges.least
    apply (F).map_injective
    rw [Functor.map_comp]
    change (F).map f ≫ (idempotents Y a).hom = (F).map f
    rw [ha, Ranges.receives]
  · apply Ranges.least
    change (F).map f ≫ (F).map (Ranges.range f).hom = (F).map f
    rw [← Functor.map_comp, Ranges.receives]

theorem transport_pull {X Y : SplitObject (CodedProgramCategory 𝗣𝗔)} (f : X ⟶ Y) (a : Idem Y) :
    idempotents X (Idem.pull f a) = Idem.pull ((F).map f) (idempotents Y a) := by
  apply Idem.ext
  change (F).map (rst (f ≫ a.hom)) = rst ((F).map f ≫ (F).map a.hom)
  rw [preserves_restrictions (f ≫ a.hom), Functor.map_comp]

def conclusion (Γ : Carrier) :=
  PrintedSentenceMorphism.comparison.functor.map ((J).map (EquationalSentenceDomains.conclusion Γ))

private theorem represented_program {X Y : PredicateCategory 𝗣𝗔} (f : X ⟶ Y) (i : ℕ)
    (hi : FailureOfComposition.ProofSearch.Uniform 𝗣𝗔 (OriginalTrace.sectionGraph i) (chosenGraph 𝗣𝗔 f).graph) :
    (PrintedSentenceMorphism.comparison.functor.map ((J).map f)).hom.hom =
      OriginalTrace.homEquiv 𝗣𝗔 (ProgramClasses.number 𝗣𝗔) (ProgramClasses.number 𝗣𝗔) (Quotient.mk _ i) := by
  apply InducedCategory.hom_ext
  change (𝟙 (omegaObject 𝗣𝗔)) ≫ ((J).map f).hom.hom ≫ (𝟙 _) =
    (ProgramClasses.arrow 𝗣𝗔 (ProgramClasses.number 𝗣𝗔) (ProgramClasses.number 𝗣𝗔) i).hom
  rw [Category.id_comp, Category.comp_id]
  apply CodedHom.ext
  apply programClass_ext 𝗣𝗔
  intro M _ _ x y
  exact (chosenGraph_eval 𝗣𝗔 f M x y).symm.trans
    ((SyntacticModel.uniform_model 𝗣𝗔 M hi x y).symm.trans
      ((SyntacticModel.uniform_model 𝗣𝗔 M (OriginalTrace.section_comparison 𝗣𝗔 i) x y).trans
        (ProgramClasses.arrow_relation 𝗣𝗔 _ _ i M x y).symm))

theorem conclusion_program (Γ : Carrier) :
    (conclusion Γ).hom.hom = OriginalTrace.homEquiv 𝗣𝗔 (ProgramClasses.number 𝗣𝗔) (ProgramClasses.number 𝗣𝗔)
      (Quotient.mk _ (EquationalSentenceDomains.conclusionIndex Γ)) :=
  represented_program _ _ (EquationalSentenceDomains.index_represents Γ)

def theory (Γ : Carrier) : Idem (S).obj := Ranges.range (conclusion Γ).hom

def negation : (S).obj ⟶ (S).obj := (F).map EquationalSentenceDomains.sentenceNegation

theorem theory_transport (Γ : Carrier) :
    idempotents _ (EquationalSentenceDomains.theory Γ) = theory Γ :=
  transport_range ((J).map (EquationalSentenceDomains.conclusion Γ)).hom

theorem range_class (Γ : Carrier) :
    (theory Γ).hom.hom.hom.val = predicateClass 𝗣𝗔 (EquationalSentenceDomains.provability Γ) := by
  rw [← theory_transport]
  change ((𝟙 (omegaObject 𝗣𝗔)) ≫ (EquationalSentenceDomains.theory Γ).hom.hom ≫ (𝟙 _)).val = _
  simpa only [Category.id_comp, Category.comp_id] using EquationalSentenceDomains.range_class Γ

theorem identity_class :
    (𝟙 (S).obj : SplitObject.Hom (C := PrintedSentenceMorphism.Base 𝗣𝗔) (S).obj (S).obj).hom.hom.val =
      predicateClass 𝗣𝗔 ArithmeticWordSentences.predicate := by
  change ((𝟙 (omegaObject 𝗣𝗔)) ≫ (predicateIdem 𝗣𝗔 ArithmeticWordSentences.predicate).hom ≫ (𝟙 _)).val = _
  rw [Category.id_comp, Category.comp_id]
  rfl

theorem source_noncoverage (d : ℕ) (hd : 𝗣𝗔 ⊢ diagonalSentence OriginalTrace.graph d) (Γ : Carrier)
    (hPA : ArithmeticNamedAxiomComparison.ExtendsPA (EquationalArithmeticComparison.formulaAxioms Γ))
    (hc : Entailment.Consistent (ArithmeticNamedProofConnectives.system (EquationalArithmeticComparison.formulaAxioms Γ))) :
    theory Γ ⊔ Idem.pull negation (theory Γ) ≠ ⊤ := by
  let E := idempotents ArithmeticWordSentences.object.obj
  intro h
  apply EquationalWordComparison.source_noncoverage (d := d) (Γ := Γ) (hPA := hPA) (hc := hc) (hd := hd)
  apply E.injective
  rw [E.map_sup, E.map_top]
  simpa only [E, transport_pull, theory_transport, negation] using h

end CategoricalEssentialIncompleteness.V46.EquationalSentenceNormalization
