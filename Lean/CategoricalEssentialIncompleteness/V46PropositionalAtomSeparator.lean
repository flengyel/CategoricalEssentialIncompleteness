/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.ForkProofComputability
public import CategoricalEssentialIncompleteness.NumericalInseparability

/-! # A recursive separator obtained from a complete consistent propositional extension -/

@[expose] public section

open CategoricalEssentialIncompleteness.LocalConnectedness.ForkSyntax

namespace CategoricalEssentialIncompleteness.PropositionalAtomSeparator

/-- In a complete, consistent, computably enumerable set of propositional
theorems, membership of the named atom is decidable. -/
theorem decidable_atoms (T : Set Formula) (enumerable : REPred (· ∈ T))
    (complete : ∀ φ : Formula, φ ∈ T ∨ Formula.neg φ ∈ T)
    (consistent : ∀ φ : Formula, ¬(φ ∈ T ∧ Formula.neg φ ∈ T)) :
    ComputablePred (fun n => Formula.atom n ∈ T) := by
  have positive : REPred (fun n => Formula.atom n ∈ T) :=
    enumerable.comp Formula.atom_computable
  have negative : REPred (fun n => Formula.neg (Formula.atom n) ∈ T) :=
    enumerable.comp (Formula.neg_computable.comp Formula.atom_computable)
  apply ComputablePred.computable_iff_re_compl_re'.mpr
  refine ⟨positive, negative.of_eq ?_⟩
  intro n
  exact ⟨fun hn hp => consistent (.atom n) ⟨hp, hn⟩,
    fun hp => (complete (.atom n)).resolve_left hp⟩

/-- Take the recursive separator to be the indices of provable atoms.
The extension supplies both signed inclusions. -/
theorem separates (A B : Set ℕ) (T : Set Formula) (enumerable : REPred (· ∈ T))
    (complete : ∀ φ : Formula, φ ∈ T ∨ Formula.neg φ ∈ T)
    (consistent : ∀ φ : Formula, ¬(φ ∈ T ∧ Formula.neg φ ∈ T))
    (positive : ∀ n ∈ A, Formula.atom n ∈ T)
    (negative : ∀ n ∈ B, Formula.neg (Formula.atom n) ∈ T) :
    ∃ D : Set ℕ, ComputablePred (· ∈ D) ∧ A ⊆ D ∧ Disjoint D B := by
  refine ⟨{n | Formula.atom n ∈ T}, decidable_atoms T enumerable complete consistent,
    fun n hn => positive n hn, Set.disjoint_left.mpr ?_⟩
  intro n hp hb
  exact consistent (.atom n) ⟨hp, negative n hb⟩

theorem no_complete_extension {A B : Set ℕ} (inseparable : Numerical.RecursivelyInseparable A B)
    (T : Set Formula) (enumerable : REPred (· ∈ T))
    (consistent : ∀ φ : Formula, ¬(φ ∈ T ∧ Formula.neg φ ∈ T))
    (positive : ∀ n ∈ A, Formula.atom n ∈ T)
    (negative : ∀ n ∈ B, Formula.neg (Formula.atom n) ∈ T) :
    ¬ ∀ φ : Formula, φ ∈ T ∨ Formula.neg φ ∈ T := by
  intro complete
  exact inseparable.2 (separates A B T enumerable complete consistent positive negative)

end CategoricalEssentialIncompleteness.PropositionalAtomSeparator
