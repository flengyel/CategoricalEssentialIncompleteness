/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46DerivationRowWitnesses

/-! # Applications of concatenation of row witnesses for derivation constructors -/

@[expose] public section

noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped Classical
namespace CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes.Traversal

open SyntacticSyntax.Words
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

example (q : Relation) {N n : ℕ} (bound : n ≤ N) (r : M)
    (x val prf : Fin n → M) (z h : M)
    (shape : ∀ j, occurrenceVector N (x j) ≠ 0)
    (child : ∀ j, Rows
      (fun d a b : M => (FiniteSigmaOne.witnessMatrix (row q)).val.Evalb ![b,Arithmetic.pair d a])
      (occurrenceVector N (x j)) (ExponentialLists.decode (val j)) (ExponentialLists.decode (prf j)))
    (root : (FiniteSigmaOne.witnessMatrix (row q)).val.Evalb ![h,Arithmetic.pair (node n r x) z]) :
    let v := concat (joinVectors n (fun j => ExponentialLists.decode (val j))) z
    let s := concat (joinVectors n (fun j => ExponentialLists.decode (prf j))) h
    Rows (fun d a b : M => (FiniteSigmaOne.witnessMatrix (row q)).val.Evalb ![b,Arithmetic.pair d a])
      (occurrenceVector N (node n r x)) v s ∧
    (witnessed q).val.Evalb ![ExponentialLists.encode v,occurrenceVector N (node n r x)] :=
  node_witness_rows (q := q) (bound := bound) (r := r) (x := x) (val := val)
    (prf := prf) (z := z) (h := h) (shape := shape) (child := child)
    (root := root)

end CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes.Traversal

open CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes.Traversal
#print axioms Rows.append
#print axioms Rows.join
#print axioms Rows.singleton
#print axioms node_witness_rows
