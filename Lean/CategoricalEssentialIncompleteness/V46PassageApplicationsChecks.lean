/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ForkSliceWordsEvaluation
public import CategoricalEssentialIncompleteness.V46OracleConditionalDomains
public import CategoricalEssentialIncompleteness.V46InitialAtomAssignment
public import CategoricalEssentialIncompleteness.V46AssociatedClosedTheories
public import CategoricalEssentialIncompleteness.V46PropositionalAssociatedIncompleteness

/-! # Application of the proofs in Appendices B, C and E -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits
open CategoricalEssentialIncompleteness.LocalConnectedness
open CategoricalEssentialIncompleteness.V46
open SignedFirstOrder
universe v u

example : Over (⊥_ NumericalForkPartialMaps.Diagram) ≌ Discrete PUnit.{1} :=
  NumericalForkPartialMaps.emptyFamilyEquivalence

example (n a : ℕ) : n ∈ OracleComputation.K ↔
    Nat.pair (Encodable.encode (OracleComputation.simulationCode n)) a ∈ OracleComputation.A :=
  OracleComputation.K_iff_simulation_mem_A n a

variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
  {V : D} (F : NullaryPresentations V)

example {A : Pair F} {B : Theories (D := D) (V := V)} (σ : generatedObject F A ⟶ B) :
    let f := NullaryInterpretation.atomSentence (F.syntaxData A.carrier) ≫ σ.hom.hom.translation.sentence
    A.positive ≤ (Subobject.pullback f).obj B.theory.val ∧
    A.negative ≤ (Subobject.pullback f).obj
      ((Subobject.pullback B.presentation.syntaxData.sentenceNegation).obj B.theory.val) :=
  ⟨(restrict F σ).positive, (restrict F σ).negative⟩

example {X : D} (R : FirstOrderPresentation V) (a b : Subobject X)
    (T : R.Theories) (f : X ⟶ R.syntaxData.sentenceObject) :
    (Subobject.«exists» (F.interpretation R f).sentence).obj (theory F a b).val ≤ T.val ↔
      a ≤ (Subobject.pullback f).obj T.val ∧
      b ≤ (Subobject.pullback f).obj ((Subobject.pullback R.syntaxData.sentenceNegation).obj T.val) :=
  interpretation_theory_bound F R f a b T

#print axioms NumericalForkPartialMaps.emptyFamilyEquivalence
#print axioms EffectiveFork.word_extension_recursion
#print axioms ForkTupleEvaluation.center_domain
#print axioms OracleComputation.Restricted.target_separator_join
#print axioms OracleComputation.Restricted.specified_fibers
#print axioms SignedFirstOrder.initialAssignment
#print axioms SignedFirstOrder.exists_unique_translation
#print axioms AssociatedClosedTheories.essential_incomplete_of_constant
#print axioms AssociatedClosedTheories.essential_incomplete_iff
#print axioms PropositionalAssociatedIncompleteness.essential_incomplete_of_constant
#print axioms PropositionalAssociatedIncompleteness.essential_iff
