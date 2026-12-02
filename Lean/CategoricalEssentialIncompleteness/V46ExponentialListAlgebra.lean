/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ExponentialListMembership
public import CategoricalEssentialIncompleteness.V46SyntacticListsStable
public import CategoricalEssentialIncompleteness.V46MillerNamedSyntaxComparisonLists

/-! # The exponential list carrier and its parameterized folds in Proposition 6.6 -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.Limits
open FailureOfComposition.ProofSearch
open CategoricalEssentialIncompleteness.V46.SyntacticPredicates
namespace CategoricalEssentialIncompleteness.V46.ExponentialLists

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable (B : Carrier)

theorem listCarrier_encode (w : M) : (listCarrier B).val.Evalb ![encode w] ↔
    (SyntacticLists.listCarrier B).val.Evalb ![w] := by
  simp [listCarrier_eval,SyntacticLists.listCarrier_eval]

theorem listCarrier_cons (a z : M) : (listCarrier B).val.Evalb ![cons a z] ↔
    B.val.Evalb ![a] ∧ (listCarrier B).val.Evalb ![z] := by
  rw [← encode_decode z,← encode_adjoin,listCarrier_encode,SyntacticLists.listCarrier_cons,
    listCarrier_encode]

def listConversion : Graph := let L := SyntacticLists.listCarrier B; let E := encodeGraph
  .mkSigma “w z. !L.val w ∧ !E.val z w”

@[simp] theorem listConversion_eval (w z : M) : (listConversion B).val.Evalb ![w,z] ↔
    (SyntacticLists.listCarrier B).val.Evalb ![w] ∧ z = encode w := by simp [listConversion]

variable (T : ArithmeticTheory) [𝗣𝗔 ⪯ T] (V : PredicateCategory T)

def listMorphism : GraphMorphism T (SyntacticLists.listCarrier V) (listCarrier V) where
  graph := listConversion V
  support := by
    apply complete.{0} T
    intro M _ hM
    let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory (U := T) hM
    rw [models_iff,supportSentence_eval]
    intro w z h
    obtain ⟨hw,rfl⟩ := (listConversion_eval V w z).mp h
    exact ⟨hw,(listCarrier_encode V w).mpr hw⟩
  total := by
    apply complete.{0} T
    intro M _ hM
    let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory (U := T) hM
    rw [models_iff,totalSentence_eval]
    exact fun w hw => ⟨_,(listConversion_eval V w _).mpr ⟨hw,rfl⟩,
      fun z hz => ((listConversion_eval V w z).mp hz).2⟩

include T V in
theorem listMorphism_value (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (w : SyntacticLists.Obj T M (SyntacticLists.listCarrier V)) :
    ((SyntacticLists.F T M).map (representedArrow T (listMorphism T V)) w).val = encode w.val := by
  have h := (PredicateInterpretation.map_class_eq_iff T M (listMorphism T V) w _).mp rfl
  exact ((listConversion_eval V w.val _).mp h).2

def listIso : CategoryTheory.Iso (C := PredicateCategory T) (SyntacticLists.listCarrier V) (listCarrier V) := by
  apply PredicateInterpretation.isoOfModelsBijective T (listMorphism T V)
  intro M _ hM
  let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory (U := T) hM
  constructor
  · intro w v h
    apply Subtype.ext
    exact encode_injective ((listMorphism_value T V M w).symm.trans
      ((congrArg Subtype.val h).trans (listMorphism_value T V M v)))
  · intro z
    refine ⟨⟨decode z.val,(listCarrier_encode V _).mp (by simpa using z.property)⟩,Subtype.ext ?_⟩
    exact (listMorphism_value T V M _).trans (encode_decode z.val)

theorem listIso_value (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (w : SyntacticLists.Obj T M (SyntacticLists.listCarrier V)) :
    ((SyntacticLists.F T M).map (listIso T V).hom w).val = encode w.val :=
  listMorphism_value T V M w

def algebra : ListAlgebra (V : PredicateCategory T) where
  carrier := listCarrier V
  nil := (SyntacticLists.algebra T V).nil ≫ (listIso T V).hom
  cons := prod.map (𝟙 V) (listIso T V).inv ≫ (SyntacticLists.algebra T V).cons ≫ (listIso T V).hom

theorem nil_comparison : (SyntacticLists.algebra T V).nil ≫ (listIso T V).hom = (algebra T V).nil := rfl

theorem cons_comparison : (SyntacticLists.algebra T V).cons ≫ (listIso T V).hom =
    prod.map (𝟙 V) (listIso T V).hom ≫ (algebra T V).cons := by
  simp [algebra]

def stableListAlgebra : StableListAlgebra (V : PredicateCategory T) where
  algebra := algebra T V
  initial := (SyntacticLists.stableListAlgebra T V).initial.ofIso
    (SyntacticLists.Transport.constructorsIso _ _ (listIso T V) (nil_comparison T V) (cons_comparison T V))
  stable P := ((SyntacticLists.stableListAlgebra T V).stable P).ofIso
    (Miller.NamedSyntaxComparison.parameterListIso _ _ (listIso T V) (nil_comparison T V) (cons_comparison T V) P)

end CategoricalEssentialIncompleteness.V46.ExponentialLists
