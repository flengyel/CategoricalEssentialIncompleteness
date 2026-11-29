/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46MillerCodingTheorem
public import CategoricalEssentialIncompleteness.V46MillerAssociatedCategories

/-! # The associated categories for the chosen coding

Corollary 9.8 transfers the incompleteness conclusion to the associated categories
for the chosen pairing, rational enumeration and oracle-program enumeration.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits CategoryTheory.RestrictionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46.Miller.Coding
open AssociatedData AssociatedTheories AssociatedIncompleteness AssociatedStructure
open RestrictionSubobjects
variable {E : ℕ → Bits → ℕ → Part ℕ} (h : AcceptableEnumeration E)
    (b : ℕ × ℕ ≃ ℕ) (hb : Computable b) (q : ℕ → ℚ) (onto : Function.Surjective q)
    (hq : ∃ f : ℕ → ℕ, Computable f ∧ ∀ n, Rationals.q (f n) = q n)
    (a : Point) (ha : MillerAt E b q a)
local instance (P : Total.CanonicalTotal a) : Regular (Over P) := RegularSlices.regular P
local instance (P : Total.CanonicalTotal a) : FinitaryExtensive (Over P) :=
  RegularSlices.finitaryExtensive P
local instance (P : Total.CanonicalTotal a) : PreservesFiniteLimits (constantFamilyFunctor P) :=
  SliceBaseChangeGeometry.constant_preservesFiniteLimits P
local instance (P : Total.CanonicalTotal a) : Regular (PartialMaps.Tot (Over P)) :=
  SliceInseparability.PartialTotals.regular (Over P)
local instance (P : Total.CanonicalTotal a) : FinitaryExtensive (PartialMaps.Tot (Over P)) :=
  SliceInseparability.PartialTotals.extensive (Over P)

include h hb onto hq ha in
/-- Inseparability of the global subobjects for an internal consistent theory. -/
theorem global_inseparable (U : Theory a) (hExt : base a ≤ U.val)
    (hc : U.val ⊓ refutation a U = ⊥) : SubobjectInseparable U.val (refutation a U) := by
  let e := orderIso (inverses a) (syntaxData a).sentenceObject
  have ht := theory_domain a U
  have hr := refutation_domain a U
  have hx : CanonicalIncompleteness.theoremIdem a (RealClosedAxioms.theoryAxioms a)
      (RealClosedAxioms.theoryAxioms_enumerable a) ≤
      CanonicalAxiomIncompleteness.theoremIdem a U.val.arrow := by
    rw [ht, ← base_domain]
    exact (domain_le_iff (inverses a) _ _).mpr hExt
  have hc' : CanonicalAxiomIncompleteness.theoremIdem a U.val.arrow ⊓
      CanonicalAxiomIncompleteness.refutationIdem a U.val.arrow = ⊥ := by
    rw [ht, hr]
    change e U.val ⊓ e (refutation a U) = ⊥
    rw [← e.map_inf, hc, e.map_bot]
  have hi := (axiom_incompleteness h b hb q onto hq a ha U.val.arrow
    ((CanonicalAxiomIncompleteness.extends_iff_theoremIdem_le a U.val.arrow).mpr hx)
    ((CanonicalAxiomIncompleteness.consistent_iff_disjoint a U.val.arrow).mpr hc')).1.1
  exact (inseparable_iff (inverses a) _ _).mp (by simpa only [ht, hr] using hi)

include h hb onto hq ha in
/-- Corollary 9.8 for the given enumeration, pairing, rational numbering and Miller point. -/
theorem associated_categories (U : Theory a) (hExt : base a ≤ U.val)
    (hc : U.val ⊓ refutation a U = ⊥) : AssociatedCategories.Conclusions a U hc := by
  have hi := global_inseparable h b hb q onto hq a ha U hExt hc
  let ν := (constantFamilyFunctor (U.val : Total.CanonicalTotal a)).map
    (syntaxData a).sentenceNegation
  have hfamily : SubobjectInseparable (constantTheory a U).val
      ((Subobject.pullback ν).obj (constantTheory a U).val) :=
    SliceInseparability.constant (point a U) (pointDomain_terminal a)
      (syntaxData a).sentenceNegation U.val hi
  have hpar : SubobjectInseparable (actualTheoryDomain a U)
      ((Subobject.pullback (actualNegation a U)).obj (actualTheoryDomain a U)) := by
    have ht := SliceInseparability.PartialTotals.inseparable (Over (U.val : Total.CanonicalTotal a))
      _ _ hfamily
    rw [FiniteLimitSubobjects.object_pullback] at ht
    exact ht
  refine {
    turing := ⟨turingData a U⟩
    constant_theory := constantTheory_value a U
    closed_consistent := hfamily.1
    closed_extensions := fun W hx hw => SliceInseparability.noncoverage ν _ hfamily W.val hx hw
    actual_consistent := hpar.1
    actual_extensions := SliceInseparability.noncoverage (actualNegation a U) _ hpar
    actual_inseparable := hpar
    decision_domain := AssociatedStructure.decision_domain a U hc
    decision_true := AssociatedStructure.decision_true a U hc
    decision_false := AssociatedStructure.decision_false a U hc
    family_domain := AssociatedStructure.family_domain a U hc
    family_true := AssociatedStructure.family_true a U hc
    family_false := AssociatedStructure.family_false a U hc
    no_total_extension := ?_
    comparisons := ?_ }
  · intro he
    apply (BooleanPartialDecision.inseparable_iff_noTotalExtension (inverses a) _ _ hc).mp hi
    exact ((constantData a U).property.2.2 _).mp he
  · intro U' i _hi _hfac _hc
    exact ⟨postcompose_full a i, postcompose_faithful a i,
      postcompose_restriction a i, postcompose_not_essSurj a i⟩

end CategoricalEssentialIncompleteness.V46.Miller.Coding
