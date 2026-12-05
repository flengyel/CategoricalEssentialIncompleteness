/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ForkFirstOrderApplication
public import CategoricalEssentialIncompleteness.V46CategoricalDeletionLaws

/-! # The erasure of universal equality

In the fork of Proposition 10.8, the closed sentence asserting that all elements are equal
erases to a propositional theorem.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits CategoryTheory.RestrictionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46.ForkErasureWitness
open ForkDerivation.Diagram ForkFirstOrderErasure ForkErasureClosure
open ForkInternalIncompleteness (A B)
local notation "S" => firstOrder
local notation "V" => ForkFirstOrderFormula.numbers

abbrev k := (S).sentenceInclusion ≫ erase

theorem sentence_le (a b : Idem EffectiveFork.V) :
    sentenceTheory a b ≤ (Subobject.pullback k).obj (propTheory a b) := by
  rw [sentence_restriction, Subobject.pullback_comp]
  exact (Subobject.pullback (S).sentenceInclusion).monotone (formula_le a b)

def quantifiedEquality {W : Object} (x y : W ⟶ V) : W ⟶ formulas :=
  prod.lift x (prod.lift y (prod.lift (x ≫ (S).variableConstructor) (y ≫ (S).variableConstructor)
    ≫ (S).equalityConstructor) ≫ (S).quantifierConstructor) ≫ (S).quantifierConstructor

theorem erase_quantifiedEquality {W : Object} (x y : W ⟶ V) :
    quantifiedEquality x y ≫ erase = terminal.from W ≫ truth := by
  simp only [quantifiedEquality, Category.assoc, quantifier, prod.lift_snd_assoc, equality,
    terminal.comp_from_assoc]

theorem erased_conclusion {W : Object} (a b : Idem EffectiveFork.V) (x y : W ⟶ V) :
    (erasedTheory a b).Factors (quantifiedEquality x y) := by
  apply pullback_factors
  rw [erase_quantifiedEquality]
  let p := ForkPropositionalProofs.truth a b
  rw [← p.conclusion, ← Category.assoc]
  exact imageSubobject_factors_comp_self _ _

local notation "L" => firstOrder.lists
local notation "E" => firstOrder.decidableVariables

private theorem branch_true {W Z : Object} (a b : W ⟶ Z) :
    Two.branch (Two.constant W true) a b = b := by
  simpa using Two.comp_branch (Two.constant W true) a b (𝟙 W) true (by simp)

private theorem singleton_append {W : Object} (x y : W ⟶ V) :
    prod.lift (x ≫ (L).singleton) (y ≫ (L).singleton) ≫ (L).append =
      prod.lift x (y ≫ (L).singleton) ≫ (L).algebra.cons := by
  unfold StableListAlgebra.append
  rw [← Category.assoc, prod.comp_lift, prod.lift_snd, prod.lift_fst]
  change prod.lift (y ≫ (L).singleton) (x ≫ (L).singleton) ≫ (L).appendParameterValue = _
  have hx : x ≫ (L).singleton =
      prod.lift x (terminal.from W ≫ (L).algebra.nil) ≫ (L).algebra.cons := by
    simp only [StableListAlgebra.singleton, prod.comp_lift_assoc, terminal.comp_from_assoc,
      Category.comp_id]
  rw [hx, (L).appendParameterValue_cons, (L).appendParameterValue_nil]

private theorem singleton_delete {W : Object} (x : W ⟶ V) :
    prod.lift x (x ≫ (L).singleton) ≫ (L).deletion (E) = terminal.from W ≫ (L).algebra.nil := by
  simp only [StableListAlgebra.singleton, prod.comp_lift_assoc, terminal.comp_from_assoc,
    Category.comp_id, StableListAlgebra.deletion_cons_general,
      StableListAlgebra.deletion_nil_general,
    ((E).test_true_iff x x).mpr rfl, branch_true]

/-- Binding both names leaves an empty list of free variables. -/
theorem quantifiedEquality_closed {W : Object} (x y : W ⟶ V) :
    quantifiedEquality x y ≫ (S).formulaOccurrences = terminal.from W ≫ (L).algebra.nil := by
  simp only [quantifiedEquality, Category.assoc, CategoricalSyntax.quantifier_occurrences,
    prod.lift_map_assoc, Category.comp_id, CategoricalSyntax.equality_occurrences,
    CategoricalSyntax.variable_occurrences, singleton_append,
    StableListAlgebra.deletion_cons_general, singleton_delete]
  let b := prod.lift y x ≫ (E).test
  change prod.lift x (Two.branch b _ _) ≫ _ = _
  apply Two.hom_ext b <;> simp only [prod.comp_lift_assoc, Two.fiberι_branch,
    Bool.false_eq_true, ↓reduceIte, terminal.comp_from_assoc]
  · simp only [StableListAlgebra.deletion_cons_general,
      StableListAlgebra.deletion_nil_general,
      ((E).test_true_iff (Two.fiberι b false ≫ x) (Two.fiberι b false ≫ x)).mpr rfl, branch_true]
  · apply StableListAlgebra.deletion_nil_general

def sentence {W : Object} (x y : W ⟶ V) : W ⟶ (S).sentenceObject :=
  pullback.lift (quantifiedEquality x y) (terminal.from W) (quantifiedEquality_closed x y)

@[reassoc] theorem sentence_inclusion {W : Object} (x y : W ⟶ V) :
    sentence x y ≫ (S).sentenceInclusion = quantifiedEquality x y := pullback.lift_fst _ _ _

theorem erased_sentence {W : Object} (a b : Idem EffectiveFork.V) (x y : W ⟶ V) :
    ((Subobject.pullback k).obj (propTheory a b)).Factors (sentence x y) := by
  apply pullback_factors
  rw [← Category.assoc, sentence_inclusion]
  exact (pullback_factors_iff erase (propTheory a b) _).mp (erased_conclusion a b x y)

abbrev parameter := (Functor.const WalkingSpan).obj NumericalTuples.terminalObject

def name (n : ℕ) : parameter ⟶ V := (Functor.const WalkingSpan).map
  (NumericalUnderlying.point (C := NumericalTuples.unary ⟨EffectiveFork.natCarrier⟩)
    ⟨n, Set.mem_univ n⟩)

theorem names_distinct (i : Bool) :
    ((name 0).app (ForkEndpointSentences.node i)).toFun NumericalUnderlying.terminalPoint ≠
      ((name 1).app (ForkEndpointSentences.node i)).toFun NumericalUnderlying.terminalPoint := by
  intro h
  exact Nat.zero_ne_one (congrArg Subtype.val h)

/-- The point of the endpoint sentence carrier represented by ∀0 ∀1 (0 = 1). -/
def witness (i : Bool) : NumericalTuples.Point (ForkEndpointSentences.carrier i) :=
  ((sentence (name 0) (name 1)).app (ForkEndpointSentences.node i)).toFun
    NumericalUnderlying.terminalPoint

def erasedEndpoint (i : Bool) : Set (NumericalTuples.Point (ForkEndpointSentences.carrier i)) :=
  (k.app (ForkEndpointSentences.node i)).toFun ⁻¹' Set.range
    ((propTheory A B).arrow.app (ForkEndpointSentences.node i)).toFun

theorem witness_in_erasedEndpoint (i : Bool) : witness i ∈ erasedEndpoint i := by
  let f := sentence (name 0) (name 1)
  have hf : (propTheory A B).Factors (f ≫ k) :=
    (pullback_factors_iff k _ _).mp (erased_sentence A B (name 0) (name 1))
  obtain ⟨u, hu⟩ := (Subobject.factors_iff _ _).mp hf
  exact ⟨(u.app (ForkEndpointSentences.node i)).toFun NumericalUnderlying.terminalPoint,
    congrArg (fun m => m.toFun NumericalUnderlying.terminalPoint)
      (NatTrans.congr_app hu (ForkEndpointSentences.node i))⟩

theorem endpoint_subset (i : Bool) : ForkEndpointSentences.theorems i ⊆ erasedEndpoint i := by
  have h := Subobject.factors_of_le _ (sentence_le A B)
    (Subobject.factors_self (sentenceTheory A B))
  obtain ⟨u, hu⟩ := (Subobject.factors_iff _ _).mp ((pullback_factors_iff k _ _).mp h)
  rintro _ ⟨z, rfl⟩
  exact ⟨(u.app (ForkEndpointSentences.node i)).toFun z,
    congrArg (fun m => m.toFun z) (NatTrans.congr_app hu (ForkEndpointSentences.node i))⟩

/-- A proof in the two-element model must supply the nonmembership hypothesis. -/
theorem endpoint_strict_of_nonmembership (i : Bool)
    (hn : witness i ∉ ForkEndpointSentences.theorems i) :
    ForkEndpointSentences.theorems i ⊂ erasedEndpoint i := by
  refine lt_of_le_of_ne (endpoint_subset i) ?_
  intro h
  exact hn (h ▸ witness_in_erasedEndpoint i)

theorem global_strict_of_endpoint (i : Bool)
    (hn : witness i ∉ ForkEndpointSentences.theorems i) :
    sentenceTheory A B < (Subobject.pullback k).obj (propTheory A B) := by
  refine lt_of_le_of_ne (sentence_le A B) ?_
  intro he
  have hf := erased_sentence A B (name 0) (name 1)
  rw [← he] at hf
  obtain ⟨u, hu⟩ := (Subobject.factors_iff _ _).mp hf
  exact hn ⟨(u.app (ForkEndpointSentences.node i)).toFun NumericalUnderlying.terminalPoint,
    congrArg (fun m => m.toFun NumericalUnderlying.terminalPoint)
      (NatTrans.congr_app hu (ForkEndpointSentences.node i))⟩


end CategoricalEssentialIncompleteness.V46.ForkErasureWitness
