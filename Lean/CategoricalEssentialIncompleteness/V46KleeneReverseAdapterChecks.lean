/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneReverseAdapterIndexPA

/-! # The uniform unary index and its original successful deduction -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.RightWitness
open KleeneEquational.Arithmetic FunctionTerms

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

example (d g h c f : ℕ) : Primrec (adapterIndex d g h c f) := adapterIndex_primrec d g h c f

example (d g h c f : ℕ) : 𝗣𝗔 ⊢ totalSentence (adapterIndexGraph d g h c f) := adapterIndex_total d g h c f

theorem adapterIndex_accepts_history (d g h c f : ℕ) (hd : systemOK (d:M))
    (hcheck : positiveChecker (d:M) (standard g h c)) {i j x y : M}
    (hj : (adapterIndexGraph d g h c f).val.Evalb ![j,i]) (hw : UniformTrace.graph.val.Evalb ![i,x,y]) :
    ∃ p : M, accepted j x p ∧ coordinate 0 p=equationNumber (app (functionLetter f:M) [numeralValue x])
      (numeralValue y) ∧ rawOutputGraph.val.Evalb ![p,y] := by
  rw [(adapterIndexGraph_eval _ _ _ _ _ _ _).mp hj]
  exact adapter_accepts_history (standard g h c) hd (letter_cast 29 f) hcheck hw

#print axioms adapter_principal
#print axioms adapter_positive
#print axioms adapter_accepts_witness
#print axioms adapterIndexGraph_eval
#print axioms adapterIndex_primrec
#print axioms adapterIndex_total
#print axioms adapterIndex_accepts_history

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.RightWitness
