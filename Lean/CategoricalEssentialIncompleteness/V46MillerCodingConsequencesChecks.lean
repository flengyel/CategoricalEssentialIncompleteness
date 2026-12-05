/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46MillerCodingAssociated
public import CategoricalEssentialIncompleteness.V46MillerCodingEquivalence
public import CategoricalEssentialIncompleteness.V46MillerCodingExistence
public import CategoricalEssentialIncompleteness.V46MillerCodingParameterization

/-! # The Miller property and incompleteness for the chosen coding in §9 -/

@[expose] public section
noncomputable section
namespace CategoricalEssentialIncompleteness.V46.Miller.Coding

variable {E : ℕ → Bits → ℕ → Part ℕ} (hE : EffectiveEnumeration E)
    (b : ℕ × ℕ ≃ ℕ) (hb : Computable b) (q : ℕ → ℚ) (hq : ComputableRationalSequence q)

example : ∃ a : Point, MillerAt E b q a := exists_miller hE b hb q hq

example (hs : Parameterizes E b) (onto : Function.Surjective q)
    (a : Point) (ha : MillerAt E b q a)
    (Γ : Set ℕ) (hen : ∃ e, ∀ p : Bits, decodeName b p = a → ∀ n, n ∈ Γ ↔ (E e p n).Dom)
    (hext : RealClosedBounds.Extends a Γ) (hcons : TheoryDomainApplication.Consistent Γ) :
    ∃ φ : OrderedFieldSyntax.Formula, φ.freeVariables = [] ∧
      ¬ RealClosedBounds.Proof Γ φ ∧ ¬ RealClosedBounds.Proof Γ (.neg φ) :=
  (essential_incompleteness (acceptable_of_parameterizes hE b hb hs) b hb q onto hq a ha
    Γ hen hext hcons).2

#print axioms exists_miller
#print axioms acceptable_of_parameterizes
#print axioms represented_with_codes
#print axioms evaluator_turing
#print axioms cut_reduction
#print axioms equivalent_cut_inseparability
#print axioms fixed_separator
#print axioms mapped_evaluator_not_turing
#print axioms essential_incompleteness
#print axioms axiom_incompleteness
#print axioms associated_categories

end CategoricalEssentialIncompleteness.V46.Miller.Coding
