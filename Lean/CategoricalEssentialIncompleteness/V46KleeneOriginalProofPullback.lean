/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneOriginalClasses
public import CategoricalEssentialIncompleteness.V46SentenceProofPullback

/-! # The proof-code pullback for a chosen equational conclusion program

In Theorem 6.9 the first projection retains the derivation number. The second
is characterized by running the same conclusion program and reading its
value along the sentence inclusion. Both descriptions hold for every
conclusion morphism and every monomorphism selecting the sentences.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.Limits
open CategoricalEssentialIncompleteness.LocalConnectedness
open FailureOfComposition FailureOfComposition.ProofSearch
open FailureOfComposition.TypedProgramCategory FailureOfComposition.TypedRanges FailureOfComposition.UniformIndexQuotient
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.OriginalTrace.ProofCodes
open SyntacticPredicates SyntacticLists SyntacticSentenceImages

variable (T : ArithmeticTheory) [𝗣𝗔 ⪯ T]
variable {P Fm S : PredicateCategory T} (c : P ⟶ Fm) (j : S ⟶ Fm)

def index : ℕ := HistoryChecker.translate (conclusionIndex T c)

theorem index_represents : Uniform T (sectionGraph (index T c)) (chosenGraph T c).graph :=
  uniform_trans (section_comparison T _) (uniform_trans (ProgramClasses.reverse_uniform T (conclusionIndex T c))
    (SyntacticSearch.search_uniform_of_functional T (chosenGraph T c).graph (chosenGraph T c).functional))

def filteredGraph (e : ℕ) : Graph :=
  let B := sectionGraph e
  let C := sentenceCarrier T j
  .mkSigma “p z. !B.val p z ∧ !C.val z”

theorem filteredGraph_eval (e : ℕ) {M : Type} [ORingStructure M] (p z : M) :
    (filteredGraph T j e).val.Evalb ![p,z] ↔
      (sectionGraph e).val.Evalb ![p,z] ∧ (sentenceCarrier T j).val.Evalb ![z] := by
  simp [filteredGraph]

theorem filtered_functional (e : ℕ) : 𝗣𝗔 ⊢ functionalSentence (filteredGraph T j e) := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff,functionalSentence_eval]
  intro p y z hy hz
  exact computation_functional ((section_eval e p y).mp ((filteredGraph_eval T j e p y).mp hy).1)
    ((section_eval e p z).mp ((filteredGraph_eval T j e p z).mp hz).1)

def filteredIndex (e : ℕ) : ℕ := EquationalParameters.program (filteredGraph T j e)

theorem filtered_index_PA (e : ℕ) :
    Uniform 𝗣𝗔 (sectionGraph (filteredIndex T j e)) (filteredGraph T j e) :=
  ChosenTrace.realization graph agreement_PA _ (filtered_functional T j e)

def filtered (e : ℕ) : Carrier :=
  let H := filteredGraph T j e
  .mkSigma “p. ∃ z, !H.val p z”

def theoremCarrier (e : ℕ) : Carrier :=
  let B := sectionGraph e
  let C := sentenceCarrier T j
  .mkSigma “z. !C.val z ∧ ∃ p, !B.val p z”

def filteredArrow (e : ℕ) : omegaObject T ⟶ omegaObject T :=
  (ProgramClasses.arrow T (ProgramClasses.number T) (ProgramClasses.number T) (filteredIndex T j e)).hom

variable (e : ℕ) (he : Uniform T (sectionGraph e) (chosenGraph T c).graph)
include he

theorem filtered_iff (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] (p : M) :
    (filtered T j e).val.Evalb ![p] ↔ (sentenceDomain T c j).val.Evalb ![p] := by
  have h : (filtered T j e).val.Evalb ![p] ↔
      ∃ z : M, (sectionGraph e).val.Evalb ![p,z] ∧ (sentenceCarrier T j).val.Evalb ![z] := by
    simp [filtered,filteredGraph_eval]
  rw [h,sentenceDomain_eval]
  exact exists_congr fun z => (and_congr (SyntacticModel.uniform_model T M he p z) Iff.rfl).trans
    (sentenceGraph_eval T c j p z).symm

theorem range_iff (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] (z : M) :
    (imageCarrier (sectionGraph (filteredIndex T j e))).val.Evalb ![z] ↔ (theoryCarrier T c j).val.Evalb ![z] := by
  let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory (U := T) inferInstance
  simp only [imageCarrier_eval,theoryCarrier_eval,SyntacticModel.uniform_model 𝗣𝗔 M (filtered_index_PA T j e),
    filteredGraph_eval,SyntacticModel.uniform_model T M he]
  exact ⟨fun ⟨p,hp,hz⟩ => ⟨hz,p,hp⟩,fun ⟨hz,p,hp⟩ => ⟨p,hp,hz⟩⟩

theorem filtered_arrow_eq : filteredArrow T j e=sentenceProgram T c j := by
  apply CodedHom.ext
  apply programClass_ext T
  intro M _ _ p z
  let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory (U := T) inferInstance
  calc
    _ ↔ (ProgramClasses.nativeGraph (filteredIndex T j e)).val.Evalb ![p,z] :=
      ProgramClasses.arrow_relation T (ProgramClasses.number T) (ProgramClasses.number T) _ M p z
    _ ↔ (sectionGraph (filteredIndex T j e)).val.Evalb ![p,z] :=
      (SyntacticModel.uniform_model T M (section_comparison T _) p z).symm
    _ ↔ (filteredGraph T j e).val.Evalb ![p,z] :=
      SyntacticModel.uniform_model 𝗣𝗔 M (filtered_index_PA T j e) p z
    _ ↔ _ := (filteredGraph_eval T j e p z).trans
      ((and_congr (SyntacticModel.uniform_model T M he p z) Iff.rfl).trans (sentenceProgram_model T c j M p z).symm)

theorem filtered_range : rangeArrow T (filteredArrow T j e)=(predicateIdem T (theoremCarrier T j e)).hom := by
  rw [filtered_arrow_eq T c j e he,sentenceProgram_range]
  apply CodedHom.ext
  change predicateClass T (theoryCarrier T c j)=predicateClass T (theoremCarrier T j e)
  apply programClass_ext T
  intro M _ _ x y
  rw [predicateClass_model,predicateClass_model]
  simp [theoremCarrier,theoryCarrier_eval,imageCarrier_eval,SyntacticModel.uniform_model T M he]

theorem filtered_inclusion : T ⊢ inclusionSentence (filtered T j e) (sentenceDomain T c j) := by
  apply complete.{0} T
  intro M _ _
  rw [models_iff,inclusionSentence_eval]
  exact fun p => (filtered_iff T c j e he M p).mp

def domainIso : CategoryTheory.Iso (C := PredicateCategory T) (filtered T j e) (sentenceDomain T c j) :=
  PredicateInterpretation.isoOfModelsBijective T (GraphMorphism.inclusion (filtered_inclusion T c j e he)) (by
    intro M _ _
    constructor
    · intro x y h
      apply Subtype.ext
      simpa only [PredicateInterpretation.map_inclusion_val] using congrArg Subtype.val h
    · intro y
      let x : Obj T M (filtered T j e) := ⟨y.val,(filtered_iff T c j e he M y.val).mpr y.property⟩
      exact ⟨x,Subtype.ext (PredicateInterpretation.map_inclusion_val T M _ x)⟩)

def first : @Quiver.Hom (PredicateCategory T) inferInstance (filtered T j e) P :=
  (domainIso T c j e he).hom ≫ proofInclusion T c j

theorem first_value (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] (p : Obj T M (filtered T j e)) :
    ((F T M).map (first T c j e he) p).val=p.val := by
  rw [first,Functor.map_comp_apply]
  exact (PredicateInterpretation.map_inclusion_val T M (sentenceDomain_inclusion T c j)
    ((F T M).map (domainIso T c j e he).hom p)).trans
    (PredicateInterpretation.map_inclusion_val T M (filtered_inclusion T c j e he) p)

variable [Mono j]

def second : @Quiver.Hom (PredicateCategory T) inferInstance (filtered T j e) S :=
  (domainIso T c j e he).hom ≫ proofConclusion T c j

theorem square : first T c j e he ≫ c = second T c j e he ≫ j := by
  simp only [first,second,Category.assoc,proofConclusion_square]

theorem second_value (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T]
    (p : Obj T M (filtered T j e)) (s : Obj T M S) :
    (F T M).map (second T c j e he) p=s ↔
      (sectionGraph e).val.Evalb ![p.val,((F T M).map j s).val] := by
  let q := (F T M).map (first T c j e he) p
  have value : q.val=p.val := first_value T c j e he M p
  have hs : (F T M).map c q=(F T M).map j ((F T M).map (second T c j e he) p) := by
    change (F T M).map c ((F T M).map (first T c j e he) p)=_
    simp only [← Functor.map_comp_apply,square]
  have h := (SyntacticModel.uniform_model T M he q.val ((F T M).map j s).val).trans
    (chosenGraph_map_iff T M c q ((F T M).map j s))
  rw [value,hs] at h
  exact ((mono_iff_injective ((F T M).map j)).mp inferInstance).eq_iff.symm.trans h.symm

theorem second_program (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T]
    (p : Obj T M (filtered T j e)) (s : Obj T M S) :
    (F T M).map (second T c j e he) p=s ↔
      (sectionGraph (filteredIndex T j e)).val.Evalb ![p.val,((F T M).map j s).val] := by
  let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory (U := T) inferInstance
  have sent : (sentenceCarrier T j).val.Evalb ![((F T M).map j s).val] :=
    (imageCarrier_eval (chosenGraph T j).graph _).mpr ⟨s.val,(chosenGraph_map_iff T M j s _).mpr rfl⟩
  rw [SyntacticModel.uniform_model 𝗣𝗔 M (filtered_index_PA T j e),filteredGraph_eval,and_iff_left sent]
  exact second_value T c j e he M p s

def pullbackIso : CategoryTheory.Iso (C := PredicateCategory T) (filtered T j e) (pullback c j) :=
  domainIso T c j e he ≪≫ proofPullbackIso T c j

theorem first_projection : (pullbackIso T c j e he).hom ≫ pullback.fst c j=first T c j e he := by
  simp only [pullbackIso,Iso.trans_hom,Category.assoc,proofPullbackIso_fst,first]

theorem second_projection : (pullbackIso T c j e he).hom ≫ pullback.snd c j=second T c j e he := by
  simp only [pullbackIso,Iso.trans_hom,Category.assoc,proofPullbackIso_snd,second]

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.OriginalTrace.ProofCodes
