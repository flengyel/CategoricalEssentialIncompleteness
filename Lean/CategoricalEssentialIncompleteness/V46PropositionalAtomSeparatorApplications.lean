/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46PropositionalAtomSeparator

/-! # Applications of a recursive separator obtained from a complete consistent propositional extension -/

@[expose] public section

open CategoricalEssentialIncompleteness.LocalConnectedness.ForkSyntax
namespace CategoricalEssentialIncompleteness.PropositionalAtomSeparator

example {A B : Set ℕ} (inseparable : Numerical.RecursivelyInseparable A B)
    (T : Set Formula) (enumerable : REPred (· ∈ T))
    (consistent : ∀ φ : Formula, ¬(φ ∈ T ∧ Formula.neg φ ∈ T))
    (positive : ∀ n ∈ A, Formula.atom n ∈ T)
    (negative : ∀ n ∈ B, Formula.neg (Formula.atom n) ∈ T) :
    ¬ ∀ φ : Formula, φ ∈ T ∨ Formula.neg φ ∈ T :=
  no_complete_extension (inseparable := inseparable) (T := T) (enumerable := enumerable) (consistent := consistent) (positive := positive)
    (negative := negative)

end CategoricalEssentialIncompleteness.PropositionalAtomSeparator

#print axioms CategoricalEssentialIncompleteness.PropositionalAtomSeparator.decidable_atoms
#print axioms CategoricalEssentialIncompleteness.PropositionalAtomSeparator.separates
#print axioms CategoricalEssentialIncompleteness.PropositionalAtomSeparator.no_complete_extension
