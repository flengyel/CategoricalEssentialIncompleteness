/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46MillerUniformBoxTests

/-! # Applications of searching finite dyadic box inequalities for unanimous outputs -/

@[expose] public section

noncomputable section
open Set Encodable Denumerable
namespace CategoricalEssentialIncompleteness.V46.Miller.Unanimity.Stages

open OracleProgram Cut

example :
    ∃ d : ℕ, ∀ z : Point, ∀ p ∈ representations z, ∀ e n m : ℕ,
      m ∈ numberedEval d p (Nat.pair e n) ↔
      ∀ q ∈ representations z, m ∈ numberedEval e q n :=
  exists_box_search

end CategoricalEssentialIncompleteness.V46.Miller.Unanimity.Stages

open CategoricalEssentialIncompleteness.V46.Miller.Unanimity.Stages
#print axioms violates_re
#print axioms violates_mono
#print axioms outside_box
#print axioms allViolated_re
#print axioms empty_test
#print axioms outside_list
#print axioms stage_test
#print axioms accepted_re
#print axioms accepted_mono
#print axioms accepted_unique
#print axioms exists_box_search
