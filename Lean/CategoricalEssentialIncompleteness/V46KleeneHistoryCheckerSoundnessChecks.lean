/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneHistoryCheckerSoundness

/-! # Typed consequences for the raw equational numbering -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.HistoryChecker
open PrimeCoordinates KleeneComputation.DiagonalProofBounds KleeneComputation.SignedSearch
open KleeneIndexedTheories.NativeSignedSearch

example : 𝗣𝗔 ⊢ ReverseTranslation.reverseLaws translationGraph := reverse_translation_PA

example : 𝗣𝗔 ⊢ KleeneComputation.parameterSentence computationGraph ExponentialPairing.graph
    (ReverseTranslation.parameterGraph translationGraph) := native_parameter_PA

example : ∃ d a : ℕ, (𝗣𝗔 ⊢ diagonalSentence computationGraph d) ∧
    searchLaws computationGraph d (translatedProvability (historyIndexGraph computationGraph)) a ∧
    IndependentSentenceAssignment computationGraph d (ReverseTranslation.specialize translate a) := native_assignment

#print axioms HistoryChecker.checker_value
#print axioms HistoryChecker.positive
#print axioms checker_dispatch
#print axioms extended_selects
#print axioms extended_rows
#print axioms fixed_checker_properties
#print axioms reverse_translation_PA
#print axioms native_parameter_PA
#print axioms native_assignment

end CategoricalEssentialIncompleteness.V46.KleeneEquational.HistoryChecker
