/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneTranslatedEvaluationPA

/-! # Hypotheses and PA conclusions for the evaluation indices of Lemma 6.1 -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.TranslatedEvaluation
open ReverseTranslation
local notation "G" => computationGraph

variable (R : 𝚺₁.Semisentence 2) (r : ℕ → ℕ) (hR : 𝗣𝗔 ⊢ reverseLaws R)
variable (hn : ∀ i : ℕ, R.val.Evalb ![r i,i])

example (hr : Primrec r) : Primrec₂ (compose r) := compose_primrec hr

example (j f e : ℕ) : (compositionGraph R r).val.Evalb ![j,f,e] ↔ j=compose r f e :=
  composition_nat R hR r hn j f e

example : 𝗣𝗔 ⊢ evaluationLaws ExponentialPairing.graph G (parameterGraph R) (compositionGraph R r)
    (universalIndex r) := evaluation_PA R hR r hn

example (e : ℕ) : 𝗣𝗔 ⊢ fixedSectionLaws G (parameterGraph R) (sectionIndex R r e) e :=
  fixedSection_PA R hR r hn e

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

example (e x y : M) : (G).val.Evalb ![(universalIndex r:M),ExponentialPairing.code e x,y] ↔
    (G).val.Evalb ![e,x,y] := universal_eval R hR r hn e x y

example {f e j : M} (hj : (compositionGraph R r).val.Evalb ![j,f,e]) (x z : M) :
    (G).val.Evalb ![j,x,z] ↔ ∃ y : M, (G).val.Evalb ![e,x,y] ∧ (G).val.Evalb ![f,y,z] :=
  composition_eval R hR r hn hj x z

example (e : ℕ) (a p : M) : (G).val.Evalb ![(sectionIndex R r e:M),a,p] ↔
    (parameterGraph R).val.Evalb ![p,(e:M),a] := fixedSection_eval R hR r hn e a p

example (f e x z : M) : SourceTraceComposition.resultGraph.val.Evalb ![f,e,x,z] ↔
    ∃ y : M, (G).val.Evalb ![e,x,y] ∧ (G).val.Evalb ![f,y,z] := SourceTraceComposition.result_eval f e x z

#print axioms SourceTraceComposition.trace_primrec
#print axioms SourceTraceComposition.pair_primrec
#print axioms SourceTraceComposition.pair_unique
#print axioms SourceTraceComposition.result_eval
#print axioms compose_primrec
#print axioms parameter_nat
#print axioms composition_nat
#print axioms evaluation_PA
#print axioms fixedSection_PA

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.TranslatedEvaluation
