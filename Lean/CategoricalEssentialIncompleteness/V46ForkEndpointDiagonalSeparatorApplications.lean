/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ForkEndpointDiagonalSeparator

/-! # Applications of the endpoint diagonal argument for numerical separators -/

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.RestrictionCategory CategoryTheory.CoprodStruct
open Encodable Denumerable Nat.Partrec
open scoped Classical
open FailureOfComposition.Kleene (eval)
namespace CategoricalEssentialIncompleteness.LocalConnectedness.EffectiveFork

open EnumerableCarriers (support val)
open CategoricalEssentialIncompleteness.V46.ForkTupleEvaluation

example (C : Set (ℕ × ℕ)) (hC : ComputablePred (· ∈ C))
    (hp : {x : ℕ × ℕ | Nat.pair x.1 x.2 ∈ support endpointPair0} ⊆ C)
    (hn : Disjoint C {x : ℕ × ℕ | Nat.pair x.1 x.2 ∈ support endpointPair1}) : False :=
  endpoint_no_recursive_separator (C := C) (hC := hC) (hp := hp) (hn := hn)

end CategoricalEssentialIncompleteness.LocalConnectedness.EffectiveFork

open CategoricalEssentialIncompleteness.LocalConnectedness.EffectiveFork
#print axioms diagonal_even_branch
#print axioms diagonal_odd_branch
#print axioms endpoint_parity_domains
#print axioms endpoint_tuple_value
#print axioms tuple_endpoint_parity_domains
#print axioms separator_parameter
#print axioms endpoint_no_recursive_separator
