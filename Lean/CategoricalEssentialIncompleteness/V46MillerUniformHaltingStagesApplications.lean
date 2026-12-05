/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46MillerUniformHaltingStages

/-! # Applications of finite halting stages at fixed program and input indices -/

@[expose] public section

noncomputable section
open Set Encodable Denumerable
namespace CategoricalEssentialIncompleteness.V46.Miller.Unanimity.Stages

open OracleProgram

example (e n m : ℕ) (p : Bits) :
    (∃ t, p ∈ halting e n m t) ↔ m ∈ numberedEval e p n :=
  halting_union (e := e) (n := n) (m := m) (p := p)

example (e n m : ℕ) (z : Point) :
    (∃ t, z ∉ Cut.Boxes.union (badBoxes e n m t)) ↔
      ∀ p ∈ representations z, m ∈ numberedEval e p n :=
  unanimous_iff (e := e) (n := n) (m := m) (z := z)

end CategoricalEssentialIncompleteness.V46.Miller.Unanimity.Stages

open CategoricalEssentialIncompleteness.V46.Miller.Unanimity.Stages
#print axioms onInput_run
#print axioms index_computable
#print axioms halting_word
#print axioms words_computable
#print axioms halting_zero
#print axioms halting_open
#print axioms halting_monotone
#print axioms halting_union
#print axioms badBoxes_computable
#print axioms badBoxes_spec
#print axioms outside_iff
#print axioms unanimous_iff
