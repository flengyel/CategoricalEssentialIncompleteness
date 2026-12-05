/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneIndexedConclusionSearchPA

/-! # The native conclusion index and the signed construction of Theorem 8.6 -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.IndexedConclusion
open KleeneComputation.DiagonalProofBounds KleeneComputation.SignedSearch KleeneIndexedTheories.NativeSignedSearch
local notation "A" => ArithmeticIndexedPAEnumeration.axiomCodes
local notation "G" => computationGraph
local notation "I" => historyIndexGraph G

example : 𝗣𝗔 ⊢ conclusionLaws ExponentialPairing.graph G proofDomain provability (translatedProvability I) conclusionIndex :=
  conclusion_PA

example : 𝗣𝗔 ⊢ projectionLaws ExponentialPairing.graph G UniformTrace.graph I ExponentialPairing.firstGraph
    ExponentialPairing.secondGraph (ArithmeticIndexedProvability.proofCarrier A)
    NamedArithmeticLiteralTotal.literalPredicate conclusionIndex (ArithmeticIndexedProvability.printedConclusionIndex A) := projections_PA

example : 𝗣𝗔 ⊢ diagonalSentence G diagonalIndex := diagonal_PA
example : searchLaws G diagonalIndex provability signedIndex := signed_laws
example : IndependentSentenceAssignment G diagonalIndex (EquationalParameters.specialize (M:=ℕ) signedIndex) := signed_assignment

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

example (e p z : M) :
    (G).val.Evalb ![(conclusionIndex:M),ExponentialPairing.code e p,ExponentialPairing.code e z] ↔
      UniformTrace.graph.val.Evalb ![(ArithmeticIndexedProvability.printedConclusionIndex A:M),p,
        ExponentialPairing.code (historyIndex G e) z] := native_fields e p z

example (e z : M) : provability.val.Evalb ![e,z] ↔
    ∃ q : M, (G).val.Evalb ![(conclusionIndex:M),q,ExponentialPairing.code e z] := provability_code e z

example (e z : M) : provability.val.Evalb ![e,z] ↔ (translatedProvability I).val.Evalb ![e,z] :=
  provability_comparison e z

example (e z : M) : provability.val.Evalb ![e,z] ↔
    ∃ p : SyntacticLists.Obj 𝗣𝗔 M (ArithmeticIndexedProvability.proofCarrier A),
      ((SyntacticLists.F 𝗣𝗔 M).map (ArithmeticIndexedProvability.rawConclusion A) p).val=⟪historyIndex G e,z⟫ :=
  proof_points e z

example (e z : M) (p : SyntacticLists.Obj 𝗣𝗔 M (ArithmeticIndexedProvability.proofCarrier A)) :
    (G).val.Evalb ![(conclusionIndex:M),ExponentialPairing.code e p.val,ExponentialPairing.code e z] ↔
      ((SyntacticLists.F 𝗣𝗔 M).map (ArithmeticIndexedProvability.printedConclusion A) p).val =
        ExponentialPairing.code (historyIndex G e) z := proof_point_at e z p

#print axioms conclusion_PA
#print axioms projections_PA
#print axioms conclusion_projections
#print axioms proof_point_at
#print axioms proof_points
#print axioms provability_comparison
#print axioms axiom_comparison
#print axioms signed_laws
#print axioms translated_laws
#print axioms signed_assignment

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.IndexedConclusion
