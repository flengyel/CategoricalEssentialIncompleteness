/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46SyntacticPredicates
public import CategoricalEssentialIncompleteness.V46SequenceComputationLaws

/-! # A program for the partial identity of an existential predicate

For a unary existential predicate C, §6 uses Montagna’s equation (*) on
p. 109 to represent its partial identity. The search index for the identity
graph returns its input exactly where C holds. The same ordinary index works
for the history, bounded-certificate and sequence presentations below.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ConcreteEvaluator FailureOfComposition.ProofSearch
open CategoricalEssentialIncompleteness.V46
open SyntacticPredicates

namespace CategoricalEssentialIncompleteness.V46.SyntacticPartialIdentity

/-- A single ordinary program tests the given Σ₁ condition and returns its input. -/
noncomputable def index (C : Carrier) : ℕ := SyntacticSearch.searchIndex (GraphMorphism.identityGraph C)

theorem history_uniform (C : Carrier) :
    Uniform 𝗣𝗔 (eventualGraph (index C)) (GraphMorphism.identityGraph C) :=
  SyntacticSearch.search_uniform_of_functional 𝗣𝗔 _ (GraphMorphism.identity 𝗣𝗔 C).functional

/-- The certificate and sequence evaluators use the same index at every input of every PA model. -/
theorem certificate_and_sequence_uniform (C : Carrier) :
    Uniform 𝗣𝗔 (KleeneComputation.programSection CertificateNumbering.graph (index C))
      (GraphMorphism.identityGraph C) ∧
    Uniform 𝗣𝗔 (KleeneComputation.programSection SequenceComputationNumbering.graph (index C))
      (GraphMorphism.identityGraph C) := by
  have compare (G : 𝚺₁.Semisentence 3)
      (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (e x y : M),
        G.val.Evalb ![e,x,y] ↔ UniformTrace.graph.val.Evalb ![e,x,y]) :
      Uniform 𝗣𝗔 (KleeneComputation.programSection G (index C)) (GraphMorphism.identityGraph C) := by
    apply complete.{0} 𝗣𝗔
    intro M _ hM
    rw [models_iff, uniformSentence_eval]
    intro x y
    have hj := consequence_iff.mp (Theory.Proof.sound (history_uniform C)) M hM
    rw [models_iff, uniformSentence_eval] at hj
    have hc := canonicalPartrecGraphFormula_eval_iff_eventualGraph (M := M) (index C) x y
    simp only [numeral_eq_natCast_app] at hc
    have result := (h M (index C : M) x y).trans (hc.trans (hj x y))
    simpa [KleeneComputation.programSection, numeral_eq_natCast_app] using result
  exact ⟨compare _ (fun M _ _ => CertificateNumbering.least_graph (M := M)),
    compare _ (fun M _ _ => SequenceComputationNumbering.graph_eval (M := M))⟩

theorem partial_identity_eval {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (C : Carrier) (x y : M) : (eventualGraph (index C)).val.Evalb ![x,y] ↔ C.val.Evalb ![x] ∧ y = x := by
  have h := consequence_iff.mp (Theory.Proof.sound (history_uniform C)) M inferInstance
  rw [models_iff, uniformSentence_eval] at h
  simpa [GraphMorphism.identityGraph] using h x y

end CategoricalEssentialIncompleteness.V46.SyntacticPartialIdentity
