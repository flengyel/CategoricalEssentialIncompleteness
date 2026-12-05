/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46SyntaxWordPaths
public import CategoricalEssentialIncompleteness.V46SyntaxPathPrograms

/-! # The change of codes between the printed syntax words and sort-stack paths

The source uses the exponential code for lists of constructor records.
Each edge in the target stores the corresponding polynomial label and its
lower stack. The common endpoint distinguishes terms from formulas. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords.StackEdges
open SyntacticPredicates SyntacticSyntax SyntacticSyntax.Coding SyntacticSyntax.Postfix
open Constructor
variable (d : ℕ) (V : Carrier) (σ π : ℕ → Carrier) (sort : Bool)
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local notation "A" => termShape V σ d
local notation "B" => formulaShape V π d

def recordPrinted (z : M) : M := decorate A B (toPolynomialWord d z)
def readPrinted (p : M) : M := fromPolynomialWord d (labels p)

def PathOfSort (p : M) : Prop :=
  Composable A B p ∧ before p (len p) = adjoin (if sort then 1 else 0) 0

theorem record_path (z : M) (h : (printedCarrier d V σ π sort).val.Evalb ![z]) :
    PathOfSort d V σ π sort (recordPrinted d V σ π z) := by
  have hw := ((printedCarrier_eval d V σ π sort z).mp h).2
  obtain ⟨p, hp, he, ht⟩ := (word_iff_path A B sort _).mp hw
  simpa only [recordPrinted, ← he, decorate_labels A B p hp] using
    (show PathOfSort d V σ π sort p from ⟨hp, ht⟩)

theorem read_word (p : M) (h : PathOfSort d V σ π sort p) :
    (printedCarrier d V σ π sort).val.Evalb ![readPrinted d p] :=
  native_to_printed d V σ π sort _ ((word_iff_path A B sort _).mpr ⟨p, h.1, rfl, h.2⟩)

theorem read_recordPrinted (z : M) (h : (printedCarrier d V σ π sort).val.Evalb ![z]) :
    readPrinted d (recordPrinted d V σ π z) = z := by
  rw [readPrinted, recordPrinted, labels_decorate]
  exact from_to V σ π d z ((printedCarrier_eval d V σ π sort z).mp h).1

theorem record_readPrinted (p : M) (h : PathOfSort d V σ π sort p) :
    recordPrinted d V σ π (readPrinted d p) = p := by
  rw [recordPrinted, readPrinted, to_from V σ π d _ (labels_coefficients A B p h.1)]
  exact decorate_labels A B p h.1

theorem recordPrinted_primrec : Primrec (recordPrinted d V σ π (M := ℕ)) :=
  (decorate_primrec A B).comp (toWord_primrec d)

theorem readPrinted_primrec : Primrec (readPrinted d (M := ℕ)) :=
  (fromWord_primrec d).comp labels_primrec

/-- The graph retains both the source word and the path to its singleton endpoint. -/
def recordGraph : 𝚺₁.Semisentence 2 :=
  let W := printedCarrier d V σ π sort
  let E := toWordGraph d
  let P := prefixEdgesGraph A B
  .mkSigma “z p. !W.val z ∧ ∃ w n, !E.val w z ∧ !lenDef.val n w ∧ !P.val p w w n”

@[simp] theorem recordGraph_eval (z p : M) :
    (recordGraph d V σ π sort).val.Evalb ![z, p] ↔
    (printedCarrier d V σ π sort).val.Evalb ![z] ∧ p = recordPrinted d V σ π z := by
  simp [recordGraph, recordPrinted, decorate]

def pathCarrier : Carrier := let G := recordGraph d V σ π sort
  .mkSigma “p. ∃ z, !G.val z p”

theorem pathCarrier_eval (p : M) :
    (pathCarrier d V σ π sort).val.Evalb ![p] ↔ PathOfSort d V σ π sort p := by
  have he : (pathCarrier d V σ π sort).val.Evalb ![p] ↔
      ∃ z : M, (printedCarrier d V σ π sort).val.Evalb ![z] ∧ p = recordPrinted d V σ π z := by
    simp [pathCarrier]
  refine he.trans ⟨?_, ?_⟩
  · rintro ⟨z, hz, rfl⟩
    exact record_path d V σ π sort z hz
  · intro hp
    exact ⟨readPrinted d p, read_word d V σ π sort p hp, (record_readPrinted d V σ π sort p hp).symm⟩

variable (T : ArithmeticTheory) [𝗣𝗔 ⪯ T]

def pathMorphism : GraphMorphism T (printedCarrier d V σ π sort) (pathCarrier d V σ π sort) where
  graph := recordGraph d V σ π sort
  support := by
    apply complete.{0} T
    intro M _ hM
    let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory (U := T) hM
    rw [models_iff, supportSentence_eval]
    intro z p h
    obtain ⟨hz, rfl⟩ := (recordGraph_eval d V σ π sort z p).mp h
    exact ⟨hz, (pathCarrier_eval d V σ π sort _).mpr (record_path d V σ π sort z hz)⟩
  total := by
    apply complete.{0} T
    intro M _ hM
    let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory (U := T) hM
    rw [models_iff, totalSentence_eval]
    intro z hz
    exact ⟨_, (recordGraph_eval d V σ π sort z _).mpr ⟨hz, rfl⟩,
      fun p hp => ((recordGraph_eval d V σ π sort z p).mp hp).2⟩

theorem pathMorphism_value (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (z : SyntacticLists.Obj T M (printedCarrier d V σ π sort)) :
    ((SyntacticLists.F T M).map (representedArrow T (pathMorphism d V σ π sort T)) z).val =
      recordPrinted d V σ π z.val :=
  ((recordGraph_eval d V σ π sort z.val _).mp
    ((PredicateInterpretation.map_class_eq_iff T M (pathMorphism d V σ π sort T) z _).mp rfl)).2

def pathIso : Iso (C := PredicateCategory T) (printedCarrier d V σ π sort) (pathCarrier d V σ π sort) := by
  apply PredicateInterpretation.isoOfModelsBijective T (pathMorphism d V σ π sort T)
  intro M _ hM
  let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory (U := T) hM
  constructor
  · intro x y he
    apply Subtype.ext
    have hxy := (pathMorphism_value d V σ π sort T M x).symm.trans
      ((congrArg Subtype.val he).trans (pathMorphism_value d V σ π sort T M y))
    simpa only [read_recordPrinted d V σ π sort x.val x.property,
      read_recordPrinted d V σ π sort y.val y.property] using congrArg (readPrinted d) hxy
  · intro p
    have hp := (pathCarrier_eval d V σ π sort p.val).mp p.property
    refine ⟨⟨_, read_word d V σ π sort p.val hp⟩, Subtype.ext ?_⟩
    exact (pathMorphism_value d V σ π sort T M _).trans (record_readPrinted d V σ π sort p.val hp)

end CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords.StackEdges
