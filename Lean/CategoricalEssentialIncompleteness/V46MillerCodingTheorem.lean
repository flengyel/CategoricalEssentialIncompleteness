/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46MillerCodingApplications
public import CategoricalEssentialIncompleteness.V46MillerCodingCuts
public import CategoricalEssentialIncompleteness.V46MillerCodingEnumerable

/-! # Essential incompleteness for the chosen oracle enumeration

Theorem 9.7 applies to each uniformly enumerable consistent extension for the
chosen pairing, rational enumeration and oracle-program enumeration.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open CategoryTheory CategoryTheory.RestrictionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46.Miller.Coding
attribute [instance 2000] Uniform.nativeRestriction

variable {E : ℕ → Bits → ℕ → Part ℕ} (h : AcceptableEnumeration E)
    (b : ℕ × ℕ ≃ ℕ) (hb : Computable b) (q : ℕ → ℚ) (onto : Function.Surjective q)
    (hq : ∃ f : ℕ → ℕ, Computable f ∧ ∀ n, Rationals.q (f n) = q n)
    (a : Point) (ha : MillerAt E b q a)

include h hb onto hq ha in
open Incompleteness in
/-- Theorem 9.7 for the given enumeration, pairing and rational numbering, and
every axiom set semidecided by one index on all the names of the given point. -/
theorem essential_incompleteness (Γ : Set ℕ)
    (hΓ : ∃ e, ∀ p : Bits, decodeName b p = a → ∀ n, n ∈ Γ ↔ (E e p n).Dom)
    (hext : RealClosedBounds.Extends a Γ) (hcons : TheoryDomainApplication.Consistent Γ) :
    let he := (enumerable_iff h b hb a Γ).mpr hΓ
    (Inseparable (theoremIdem a Γ he) (refutationIdem a Γ he) ∧
      theoremIdem a Γ he ⊔ refutationIdem a Γ he ≠ ⊤) ∧
    ∃ φ : OrderedFieldSyntax.Formula, φ.freeVariables = [] ∧
      ¬ RealClosedBounds.Proof Γ φ ∧ ¬ RealClosedBounds.Proof Γ (.neg φ) :=
  CodingApplications.theory_incompleteness a (cuts_inseparable h b hb q onto hq a ha)
    Γ ((enumerable_iff h b hb a Γ).mpr hΓ) hext hcons

local notation "V" => (NamedPostfixEncoding.variableCarrier :
  SyntacticPredicates.PredicateCategory 𝗣𝗔)
local notation "S" => NamedSyntaxComparison.canonicalPresentedSyntax a (V)
  OrderedFieldSyntax.functionSymbols OrderedFieldSyntax.relationSymbols OrderedFieldSyntax.bound

include h hb onto hq ha in
open CanonicalAxiomIncompleteness in
/-- Every axiom subobject of the sentence object has the same incompleteness conclusion. -/
theorem axiom_incompleteness {A : Total.CanonicalTotal a}
    (m : A ⟶ (S).sentenceObject) [Mono m]
    (hext : RealClosedBounds.Extends a (recoveredCodes a m))
    (hcons : TheoryDomainApplication.Consistent (recoveredCodes a m)) :
    (Inseparable (theoremIdem a m) (refutationIdem a m) ∧
      theoremIdem a m ⊔ refutationIdem a m ≠ ⊤) ∧
    ∃ φ : OrderedFieldSyntax.Formula, φ.freeVariables = [] ∧
      ¬ RealClosedBounds.Proof (recoveredCodes a m) φ ∧
      ¬ RealClosedBounds.Proof (recoveredCodes a m) (.neg φ) :=
  CodingApplications.axiom_incompleteness a (cuts_inseparable h b hb q onto hq a ha) m hext hcons

end CategoricalEssentialIncompleteness.V46.Miller.Coding
