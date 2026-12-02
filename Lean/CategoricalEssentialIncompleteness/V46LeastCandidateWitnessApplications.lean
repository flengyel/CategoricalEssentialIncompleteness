/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46LeastCandidateWitness

/-! # Applications of selection of the first coordinate of the least successful witness pair -/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Encodable FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped FFL.FirstOrder.Arithmetic
open Nat.ArithPart₁
open CategoricalRiceShapiro.ArithmeticCode CategoricalRiceShapiro.Evaluator
open FailureOfComposition
open FailureOfComposition.ProgramGraph FailureOfComposition.ArithmeticCodeCompiler
open FailureOfComposition.ConcreteEvaluator FailureOfComposition.SigmaOneSearch
open FailureOfComposition.SigmaOneRealization FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.SyntacticSearch.CandidateWitnessSearch

example (F : Graph) : 𝗣𝗔 ⊢ domainSentence (index F) F :=
  search_domain (F := F)

example (T : ArithmeticTheory) [𝗣𝗔 ⪯ T]
    (F : Graph) (hF : T ⊢ functionalSentence F) :
    Uniform T (eventualGraph (index F)) F :=
  search_uniform_of_functional (T := T) (F := F) (hF := hF)

end CategoricalEssentialIncompleteness.V46.SyntacticSearch.CandidateWitnessSearch

#print axioms CategoricalEssentialIncompleteness.V46.SyntacticSearch.CandidateWitnessSearch.certifies_primrec
#print axioms CategoricalEssentialIncompleteness.V46.SyntacticSearch.CandidateWitnessSearch.exists_certificate
#print axioms CategoricalEssentialIncompleteness.V46.SyntacticSearch.CandidateWitnessSearch.graph_iff_first_candidate
#print axioms CategoricalEssentialIncompleteness.V46.SyntacticSearch.CandidateWitnessSearch.search_sound
#print axioms CategoricalEssentialIncompleteness.V46.SyntacticSearch.CandidateWitnessSearch.search_domain
#print axioms CategoricalEssentialIncompleteness.V46.SyntacticSearch.CandidateWitnessSearch.search_uniform_of_functional
#print axioms CategoricalEssentialIncompleteness.V46.SyntacticSearch.CandidateWitnessSearch.functional_search
