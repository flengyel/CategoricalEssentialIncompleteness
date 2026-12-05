/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneCheckerConservativeExtensionPA
public import CategoricalEssentialIncompleteness.V46KleeneHistoryChecker
public import CategoricalEssentialIncompleteness.V46KleenePrimitiveRecursiveRowSemantics
public import CategoricalEssentialIncompleteness.V46KleeneReverseAdapterLawsPA

/-! # The reverse translation for the fixed history checker

The checker for the bounded history matrix supplies a finite primitive-
recursive definition tree. Its defining equations remain valid
when the three reserved symbols receive their history interpretations.
The resulting PA proof gives both the parameter theorem and the signed
independence search for the equational computation graph.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.HistoryChecker
open PrimitiveRecursiveEquations BoundedArithmetic PrimeCoordinates
open PrimeCoordinates.DeductionSoundness PrimeCoordinates.DeductionSoundness.FiniteSignature
open PrimeCoordinates.DeductionSoundness.GuardInterpretation
open KleeneComputation.DiagonalProofBounds KleeneComputation.SignedSearch KleeneIndexedTheories.NativeSignedSearch

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The root function symbol of the history checker computes the bounded
four-argument test for each assignment in the model of PA. -/
theorem checker_dispatch (a : M → M) : WitnessGuard.checkGraph.val.Evalb ![
    dispatch (helpers checker.2 3 []) (functionAt 3 []:M) 5 a,a 1,a 2,a 3,a 4] := by
  have ha : (fun j : Fin 4 => a ((j.val+1:ℕ):M)) = ![a 1,a 2,a 3,a 4] := by
    funext j
    fin_cases j <;> norm_num
  have hr : dispatch (helpers checker.2 3 []) (functionAt 3 []:M) 5 a =
      run checker ![a 1,a 2,a 3,a 4] := by
    rw [BoundedArithmetic.run,←ha]
    exact root_dispatch (helpers_selects checker.2 3 []) a
  rw [hr]
  exact checker_value (a 1) (a 2) (a 3) (a 4)

/-- Every operation of the original finite definition retains its meaning
at its allocated symbol and arity, for each default and internal index. -/
theorem extended_selects (d i : M) :
    Selects (adapterSignature 0 1 rootLetter 2 d i (helpers checker.2 3 [])) checker.2 3 [] := by
  intro r hr a
  have h := addressed_dispatch_three (r.reverse++[]) d i (↑((profile checker.2 r).arity+1:ℕ):M)
    (helpers checker.2 3 []) checker_dispatch a
  exact h.trans (helpers_selects checker.2 3 [] r hr a)

/-- Every axiom of the history checker is true under all assignments after adding
the three reserved function symbols. -/
theorem extended_rows (d i : M) {q : M} (hq : memberAt (baseProgram:M) q) :
    satisfies (interpretation (adapterSignature 0 1 rootLetter 2 d i (helpers checker.2 3 []))) q :=
  rows_satisfied (extended_selects d i) hq

theorem fixed_checker_properties : checkerProperties baseProgram 0 1 rootLetter 2 M :=
  ⟨positive,fun i d => ⟨helpers checker.2 3 [],fun _ h => extended_rows d i h⟩⟩

end Models

/-- The ordinary program constructor is total on indices, and its output
graph in Kleene's equational numbering agrees with the history graph in PA. -/
theorem reverse_translation_PA : 𝗣𝗔 ⊢ ReverseTranslation.reverseLaws translationGraph :=
  reverseLaws_of_checker baseProgram 0 1 rootLetter 2 baseProgram_isSystem
    (by unfold rootLetter; omega) (fun M _ _ => fixed_checker_properties (M := M))

theorem native_parameter_PA :
    𝗣𝗔 ⊢ KleeneComputation.parameterSentence computationGraph ExponentialPairing.graph
      (ReverseTranslation.parameterGraph translationGraph) :=
  ReverseTranslation.parameter_PA translationGraph reverse_translation_PA

/-- There are standard indices for the diagonal program and signed proof search
for the equational computation graph with the translated theory indices. -/
theorem native_assignment : ∃ d a : ℕ, (𝗣𝗔 ⊢ diagonalSentence computationGraph d) ∧
    searchLaws computationGraph d (translatedProvability (historyIndexGraph computationGraph)) a ∧
    IndependentSentenceAssignment computationGraph d (ReverseTranslation.specialize translate a) :=
  ReverseTranslation.assignment translationGraph reverse_translation_PA translate translation_primrec translation_numeral

end CategoricalEssentialIncompleteness.V46.KleeneEquational.HistoryChecker
