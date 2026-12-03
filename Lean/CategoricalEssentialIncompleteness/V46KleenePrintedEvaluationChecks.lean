/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleenePrintedEvaluationPA

/-! # Numerical assignments and their PA proofs for Lemma 6.1 and Section 8.3 -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.PrintedEvaluation
open EquationalParameters HistoryChecker
open KleeneComputation.DiagonalProofBounds KleeneComputation.SignedSearch KleeneIndexedTheories.NativeSignedSearch
local notation "G" => computationGraph
local notation "S" => EquationalParameters.specializationGraph

example : 𝗣𝗔 ⊢ TranslatedEvaluation.evaluationLaws ExponentialPairing.graph G
    (ReverseTranslation.parameterGraph translationGraph) (TranslatedEvaluation.compositionGraph translationGraph translate)
    (TranslatedEvaluation.universalIndex translate) :=
  TranslatedEvaluation.evaluation_PA translationGraph reverse_translation_PA translate translation_numeral

example (e : ℕ) : 𝗣𝗔 ⊢ TranslatedEvaluation.fixedSectionLaws G (ReverseTranslation.parameterGraph translationGraph)
    (TranslatedEvaluation.sectionIndex translationGraph translate e) e :=
  TranslatedEvaluation.fixedSection_PA translationGraph reverse_translation_PA translate translation_numeral e

example : Primrec₂ (TranslatedEvaluation.compose translate) := TranslatedEvaluation.compose_primrec translation_primrec

example : Primrec₂ (nativeParameter (M:=ℕ)) := native_primrec
example : Primrec₂ (specialize (M:=ℕ)) := specialize_primrec
example : Primrec₂ (compose (M:=ℕ)) := compose_primrec
example : 𝗣𝗔 ⊢ KleeneComputation.parameterSentence G CertificateParameters.nativePair nativeGraph := parameter_PA

example : 𝗣𝗔 ⊢ interpreterLaws G ExponentialPairing.graph CertificateParameters.nativePair
    interpreter universalIndex adapterIndex := interpreter_PA

example : 𝗣𝗔 ⊢ TranslatedEvaluation.evaluationLaws ExponentialPairing.graph G S compositionGraph
    universalIndex := evaluation_PA

example (e : ℕ) : 𝗣𝗔 ⊢ TranslatedEvaluation.fixedSectionLaws G S (sectionIndex e) e := fixedSection_PA e

example : ∃ d a : ℕ, (𝗣𝗔 ⊢ diagonalSentence G d) ∧
    searchLaws G d (translatedProvability (historyIndexGraph G)) a ∧
    IndependentSentenceAssignment G d (specialize (M:=ℕ) a) := signed_assignment

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

example (d a x y : M) : (G).val.Evalb ![nativeParameter d a,x,y] ↔ (G).val.Evalb ![d,⟪a,x⟫,y] := native_eval d a x y
example (e a : M) : specialize e a=nativeParameter (nativeParameter (adapterIndex:M) e) a := rfl
example (f e : M) : compose f e=specialize (compositionIndex:M) (ExponentialPairing.code f e) := rfl
example (e a x y : M) : (G).val.Evalb ![(adapterIndex:M),⟪e,⟪a,x⟫⟫,y] ↔
    (G).val.Evalb ![e,ExponentialPairing.code a x,y] := adapter_eval e a x y
example (e x y : M) : (G).val.Evalb ![(universalIndex:M),ExponentialPairing.code e x,y] ↔
    (G).val.Evalb ![(interpreter:M),⟪e,x⟫,y] := recoding_eval e x y
example (f e x z : M) : (G).val.Evalb ![compose f e,x,z] ↔ ∃ y : M, (G).val.Evalb ![e,x,y] ∧ (G).val.Evalb ![f,y,z] :=
  composition_eval f e x z
example (e : ℕ) (a p : M) : (G).val.Evalb ![(sectionIndex e:M),a,p] ↔ p=specialize (e:M) a := fixedSection_eval e a p

#print axioms HistoryChecker.reverse_translation_PA
#print axioms EquationalParameters.native_primrec
#print axioms EquationalParameters.native_eval
#print axioms EquationalParameters.parameter_PA
#print axioms EquationalParameters.specialize_primrec
#print axioms EquationalParameters.specialize_natCast
#print axioms interpreter_PA
#print axioms compose_primrec
#print axioms evaluation_PA
#print axioms fixedSection_PA
#print axioms signed_assignment

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.PrintedEvaluation
