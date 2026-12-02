/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46SyntacticSentenceRanges

/-! # The pullback of a conclusion morphism to sentences

In Theorem 6.9 the filtered proof predicate stores the original derivation
code. Its morphism to the sentence object runs the filtered program and
then applies the inverse of the sentence-code isomorphism.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.Limits
open CategoricalEssentialIncompleteness.V46.SyntacticPredicates
open CategoricalEssentialIncompleteness.V46.SyntacticLists

namespace CategoricalEssentialIncompleteness.V46.SyntacticSentenceImages

variable (T : ArithmeticTheory) [𝗣𝗔 ⪯ T]
variable {P Fm S : PredicateCategory T} (c : P ⟶ Fm) (j : S ⟶ Fm)

theorem sentenceDomain_inclusion : T ⊢ inclusionSentence (sentenceDomain T c j) P := by
  apply complete.{0} T
  intro M _ _
  rw [models_iff, inclusionSentence_eval]
  intro p hp
  obtain ⟨z, hz⟩ := (sentenceDomain_eval T c j p).mp hp
  exact ((chosenGraph T c).support_model M p z ((sentenceGraph_eval T c j p z).mp hz).1).1

/-- Inclusion retains the derivation code. -/
def proofInclusion : @Quiver.Hom (PredicateCategory T) inferInstance (sentenceDomain T c j) P :=
  representedArrow T (GraphMorphism.inclusion (sentenceDomain_inclusion T c j))

variable [Mono j]

def proofConclusion : @Quiver.Hom (PredicateCategory T) inferInstance (sentenceDomain T c j) S :=
  representedArrow T (sentenceMorphism T c j) ≫ (sentenceChart T j).inv

theorem proofConclusion_square : proofInclusion T c j ≫ c = proofConclusion T c j ≫ j := by
  have chart : (sentenceChart T j).inv ≫ j =
      representedArrow T (GraphMorphism.inclusion (chosenGraph T j).imageInclusionProof) := by
    apply (cancel_epi (sentenceChart T j).hom).mp
    rw [Iso.hom_inv_id_assoc, sentenceChart_over]
  rw [proofConclusion, Category.assoc, chart]
  apply PredicateInterpretation.jointly_faithful T
  intro M _ _
  apply ConcreteCategory.hom_ext
  intro p
  let z := (F T M).map (representedArrow T (sentenceMorphism T c j)) p
  have hz := (PredicateInterpretation.map_class_eq_iff T M (sentenceMorphism T c j) p z).mp rfl
  have hf := ((sentenceGraph_eval T c j p.val z.val).mp hz).1
  let q := (F T M).map (proofInclusion T c j) p
  let y : Obj T M Fm := ⟨z.val, ((chosenGraph T c).support_model M p.val z.val hf).2⟩
  have hc : (F T M).map c q = y := by
    apply (chosenGraph_map_iff T M c q y).mp
    simpa only [q, y, proofInclusion, PredicateInterpretation.map_inclusion_val] using hf
  apply Subtype.ext
  simpa only [Functor.map_comp_apply, PredicateInterpretation.map_inclusion_val] using
    congrArg Subtype.val hc

def proofToPullback : @Quiver.Hom (PredicateCategory T) inferInstance (sentenceDomain T c j) (Limits.pullback c j) :=
  pullback.lift (proofInclusion T c j) (proofConclusion T c j) (proofConclusion_square T c j)

private theorem map_first (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T]
    (p : Obj T M (sentenceDomain T c j)) :
    ((F T M).map (pullback.fst c j) ((F T M).map (proofToPullback T c j) p)).val = p.val := by
  rw [← Functor.map_comp_apply]
  simp only [proofToPullback, pullback.lift_fst, proofInclusion, PredicateInterpretation.map_inclusion_val]

instance proofToPullback_isIso : IsIso (proofToPullback T c j) := by
  apply PredicateInterpretation.isIso_of_models_bijective T
  intro M _ _
  constructor
  · intro x y h
    apply Subtype.ext
    rw [← map_first T c j M x, ← map_first T c j M y, h]
  · intro w
    let p := (F T M).map (pullback.fst c j) w
    let s := (F T M).map (pullback.snd c j) w
    let z := (F T M).map j s
    have square : (F T M).map c p = z := by
      simp only [p, z, s, ← Functor.map_comp_apply, pullback.condition]
    have sent : (sentenceCarrier T j).val.Evalb ![z.val] :=
      (imageCarrier_eval _ _).mpr ⟨s.val, (chosenGraph_map_iff T M j s z).mpr rfl⟩
    have hp : (sentenceDomain T c j).val.Evalb ![p.val] :=
      (sentenceDomain_eval T c j p.val).mpr
        ⟨z.val, (sentenceGraph_eval T c j p.val z.val).mpr
          ⟨(chosenGraph_map_iff T M c p z).mpr square, sent⟩⟩
    let q : Obj T M (sentenceDomain T c j) := ⟨p.val, hp⟩
    refine ⟨q, ?_⟩
    apply (mono_iff_injective ((F T M).map (pullback.fst c j))).mp inferInstance
    exact Subtype.ext (map_first T c j M q)

/-- The filtered proof object is isomorphic to the pullback over both projections. -/
def proofPullbackIso : CategoryTheory.Iso (C := PredicateCategory T) (sentenceDomain T c j) (Limits.pullback c j) :=
  asIso (proofToPullback T c j)

@[reassoc] theorem proofPullbackIso_fst :
    (proofPullbackIso T c j).hom ≫ pullback.fst c j = proofInclusion T c j :=
  pullback.lift_fst _ _ _

@[reassoc] theorem proofPullbackIso_snd :
    (proofPullbackIso T c j).hom ≫ pullback.snd c j = proofConclusion T c j :=
  pullback.lift_snd _ _ _

end CategoricalEssentialIncompleteness.V46.SyntacticSentenceImages
