/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneBoundedDeductionRecords
public import CategoricalEssentialIncompleteness.V46KleeneIndexedSentences

/-! # The output reader and axiom sets enumerated by equational systems

Replacing the raw first deduction with a bounded record preserves the program
index. The PA reader is total on all records. The two evaluation graphs enumerate
the same added axioms at every standard program index. The forward translation
to computation histories gives a sentence independent of each consistent fiber.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.RestrictionCategory
open FailureOfComposition FailureOfComposition.ProofSearch
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.DeductionRecord

def readerTotal (U : Graph) : ArithmeticSentence := “∀ q, ∃! y, !U.val q y”

theorem reader_total_PA : 𝗣𝗔 ⊢ readerTotal outputGraph := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simp [models_iff,readerTotal,output_eval]

theorem reader_functional_PA : 𝗣𝗔 ⊢ functionalSentence outputGraph := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simp [models_iff,functionalSentence_eval,output_eval]

theorem indexed_axioms (e z : ℕ) :
    (KleeneIndexedTheories.axioms computationGraph e).val.Evalb ![z] ↔
      (KleeneIndexedTheories.axioms graph e).val.Evalb ![z] := by
  rw [KleeneIndexedTheories.axioms_eval,KleeneIndexedTheories.axioms_eval]
  refine and_congr_right fun _ => or_congr Iff.rfl ?_
  exact exists_congr fun y => (graph_iff _ _ y).symm

local notation "E" => ArithmeticIndexedAxioms.parameter
local notation "S" => ArithmeticIndexedAxioms.sentence
local notation "F" => PredicateInterpretation.canonicalDomainFunctor 𝗣𝗔 ℕ
local notation "pt" => NamedArithmeticLiteralTotal.omegaPoint 𝗣𝗔 ℕ

theorem direct_sentences :
    ∃ q : E ⟶ S, (∀ e : ℕ, ((F).map q (pt e)).val.val =
        KleeneIndexedTheories.sentenceNumber (KleeneComputation.historyIndex computation outputGraph e)) ∧
      ∀ e : ℕ, Entailment.Consistent (ArithmeticNamedProofConnectives.system
          (KleeneIndexedTheories.axioms computationGraph e)) →
        KleeneIndexedTheories.independentAt (KleeneIndexedTheories.axioms computationGraph e)
          ((F).map q (pt e)).val.val :=
  KleeneIndexedTheories.translated_sentences (KleeneComputation.historyIndex_primrec computation outputGraph)
    (fun e x => exists_congr fun y => (graph_iff e x y).symm.trans
      (KleeneComputation.historyIndex_graph computation outputGraph reader_functional_PA e x y).symm)

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.DeductionRecord
