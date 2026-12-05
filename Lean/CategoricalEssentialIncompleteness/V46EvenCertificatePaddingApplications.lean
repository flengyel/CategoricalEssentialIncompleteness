/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46EvenCertificatePadding

/-! # Applications of changing the least certificate while preserving the program graph -/

@[expose] public section

noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
open CategoricalEssentialIncompleteness.V46.KleeneComputation
namespace CategoricalEssentialIncompleteness.V46.CertificatePadding

section Model

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

example (K : 𝚺₀.Semisentence 3) (U : Graph) (e x b y : M) :
    (trace (paddedComputation K) (paddedReader U)).val.Evalb ![e,x,b,y] ↔
      ∃ q : M, b=pad q ∧ (trace K U).val.Evalb ![e,x,q,y] :=
  padded_trace (K := K) (U := U) (e := e) (x := x) (b := b)
    (y := y)

example (K : 𝚺₀.Semisentence 3) (U : Graph) (e x q y : M)
    (h : (trace K U).val.Evalb ![e,x,q,y]) (pair : M → M → M) (fst : M → M)
    (hfst : ∀ a b, fst (pair a b)=a) :
    (trace (paddedComputation K) (paddedReader U)).val.Evalb ![e,x,pad q,y] ∧
      pair q y ≠ pair (pad q) y :=
  trace_codes_differ (K := K) (U := U) (e := e) (x := x) (q := q)
    (y := y) (h := h) (pair := pair) (fst := fst) (hfst := hfst)

end Model

example (K : 𝚺₀.Semisentence 3) (U : Graph) : 𝗣𝗔 ⊢ graphEquality K U :=
  graphEquality_PA (K := K) (U := U)

end CategoricalEssentialIncompleteness.V46.CertificatePadding

open CategoricalEssentialIncompleteness.V46.CertificatePadding
#print axioms pad_strictMono
#print axioms lt_pad
#print axioms paddedComputation_eval
#print axioms paddedReader_pad
#print axioms paddedReader_outside
#print axioms paddedReader_total
#print axioms padded_least
#print axioms padded_trace
#print axioms graphEquality_PA
#print axioms trace_codes_differ
