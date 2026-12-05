/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46CertificateIndependentSentences
public import CategoricalEssentialIncompleteness.V46CertificateRecursion
public import CategoricalEssentialIncompleteness.V46ExponentialListMembership

/-! # Computation codes, finite families, and the uniform sentence assignment -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.CertificateNumberingChecks
open CertificateNumbering CertificateParameters

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

example (e x y : M) :
    (∃ t : M, pairedTrace.val.Evalb ![e,x,t] ∧ π₂ t = y) ↔
      UniformTrace.graph.val.Evalb ![e,x,y] :=
  (graph_iff_pairedTrace e x y).symm.trans (least_graph e x y)

example (e a x y : M) :
    graph.val.Evalb ![nativeParameter (nativeParameter (adapterIndex : M) e) a,x,y] ↔
      graph.val.Evalb ![e,ExponentialPairing.code a x,y] :=
  (least_graph _ x y).trans ((specialize_eval e a x y).trans (least_graph e _ y).symm)

example (f e x z : M) :
    graph.val.Evalb ![specialize (compositionIndex : M) (ExponentialPairing.code f e),x,z] ↔
      ∃ y : M, graph.val.Evalb ![e,x,y] ∧ graph.val.Evalb ![f,y,z] :=
  composition_eval f e x z

example (e : ℕ) (a p : M) :
    graph.val.Evalb ![(sectionIndex e : M),a,p] ↔
      p = nativeParameter (nativeParameter (adapterIndex : M) (e : M)) a :=
  section_eval e a p

example {m : ℕ} (L : 𝚺₁.Semisentence 2) (D : Fin m → 𝚺₁.Semisentence 1) (z : M) :
    (ExponentialLists.listCarrier (FiniteSigmaOne.selectedEntry L D)).val.Evalb ![z] ↔
      ∀ i < ExponentialLists.length z, ∃ j : Fin m,
        L.val.Evalb ![ExponentialLists.entry z i, ORingStructure.numeral j.val] ∧
        (D j).val.Evalb ![ExponentialLists.entry z i] :=
  ExponentialLists.selected_entries L D z

example (L : 𝚺₁.Semisentence 2) (D : Fin 0 → 𝚺₁.Semisentence 1) (z : M) :
    (ExponentialLists.listCarrier (FiniteSigmaOne.selectedEntry L D)).val.Evalb ![z] ↔
      ExponentialLists.length z = 0 :=
  ExponentialLists.empty_selection L D z

end Models

example (K : 𝚺₀.Semisentence 3) (U : Graph) (P : 𝚺₁.Semisentence 3)
    (hP : 𝗣𝗔 ⊢ KleeneComputation.pairingSentence P) :
    𝗣𝗔 ⊢ KleeneComputation.traceCodeGraphSentence K U P :=
  KleeneComputation.traceCodeGraph_PA K U P hP

example : (𝗣𝗔 ⊢ evaluationLaws) ∧ ∀ e, 𝗣𝗔 ⊢ sectionLaws e := ⟨evaluation_PA, section_PA⟩

example (e : ℕ) :
    ((PredicateInterpretation.canonicalDomainFunctor 𝗣𝗔 ℕ).map CertificateIndependentSentences.sentenceMorphism
      (NamedArithmeticLiteralTotal.omegaPoint 𝗣𝗔 ℕ e)).val.val =
      NamedArithmeticFixedSubstitution.value CertificateIndependentSentences.namedAlpha
        (specialize (ArithmeticUniformSearch.index CertificateIndependentSentences.positive
          CertificateIndependentSentences.negative) e) := CertificateIndependentSentences.sentence_value e

#print axioms least_graph_PA
#print axioms output_invalid
#print axioms computation_primrec
#print axioms output_primrec
#print axioms stage_primrec
#print axioms trace_primrec
#print axioms pairedTrace_PA
#print axioms KleeneComputation.traceCodeGraph_PA
#print axioms specialize_primrec
#print axioms compose_primrec
#print axioms evaluation_PA
#print axioms section_PA
#print axioms recursion_PA
#print axioms reverse_compiler
#print axioms ExponentialLists.membership_PA
#print axioms ExponentialLists.selected_entries_PA
#print axioms ExponentialLists.empty_selection_PA
#print axioms CertificateIndependentSentences.fiber_axioms
#print axioms CertificateIndependentSentences.alpha_iff
#print axioms CertificateIndependentSentences.diagonal_equation
#print axioms CertificateIndependentSentences.independent_sentences

end CategoricalEssentialIncompleteness.V46.CertificateNumberingChecks
