/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import Mathlib.CategoryTheory.Comma.Over.StrictInitial
public import CategoricalEssentialIncompleteness.EffectiveForkFreeSemigroup
public import CategoricalEssentialIncompleteness.V46ForkTupleTuringComponents
public import CategoricalEssentialIncompleteness.V46NumericalForkPartialMaps

/-! # The empty family, nonempty words and the central evaluator in Appendix B -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.RestrictionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness

namespace CategoricalEssentialIncompleteness.V46.NumericalForkPartialMaps

/-- In Proposition B.2 a family over the empty coproduct is isomorphic to its identity family. -/
def emptyFamilyEquivalence : Over (⊥_ Diagram) ≌ Discrete PUnit.{1} :=
  overEquivOfIsInitial (⊥_ Diagram) initialIsInitial

end CategoricalEssentialIncompleteness.V46.NumericalForkPartialMaps

namespace CategoricalEssentialIncompleteness.LocalConnectedness.EffectiveFork

/-- The extension of a total morphism to nonempty words satisfies the singleton and
last-letter recursion at the center and both endpoints. -/
theorem word_extension_recursion (M : InternalSemigroup) (Y : Object)
    (f : Y ⟶ M.carrier) (hf : isTotal f) :
    ∃! k : words Y ⟶ M.carrier, isTotal k ∧ wordSingleton Y ≫ k = f ∧
      wordConcatenate Y ≫ k = productMap k k ≫ M.multiplication ∧
      (productMap (𝟙 (words Y)) (wordSingleton Y) ≫ wordConcatenate Y) ≫ k =
        productMap k f ≫ M.multiplication := by
  obtain ⟨k, ⟨ht, hs, hc⟩, hk⟩ := internal_free_semigroup M Y f hf
  refine ⟨k, ⟨ht, hs, hc, ?_⟩, fun j hj => hk j ⟨hj.1, hj.2.1, hj.2.2.1⟩⟩
  have hcomp : productMap (𝟙 (words Y)) (wordSingleton Y) ≫ productMap k k =
      productMap ((𝟙 (words Y)) ≫ k) (wordSingleton Y ≫ k) :=
    Hom.ext (EnumerableCarriers.partialProdMap_comp _ _ _ _)
      (EnumerableCarriers.partialProdMap_comp _ _ _ _) (EnumerableCarriers.partialProdMap_comp _ _ _ _)
  rw [Category.assoc, hc, ← Category.assoc, hcomp, Category.id_comp, hs]

end CategoricalEssentialIncompleteness.LocalConnectedness.EffectiveFork

namespace CategoricalEssentialIncompleteness.V46.ForkTupleEvaluation

open FailureOfComposition.Kleene (eval)

/-- The central component is defined just when the central program halts and both
endpoint programs return the corresponding projections of its value. -/
theorem center_domain (k p₀ p₁ p₂ l x₀ x₁ x₂ : ℕ) :
    (binaryValue (evaluatedTau .zero) (EffectiveFork.quadCode (k,p₀,p₁,p₂))
      (EffectiveFork.quadCode (l,x₀,x₁,x₂))).Dom ↔ ∃ h y₀ y₁ y₂ : ℕ,
      EffectiveFork.quadCode (h,y₀,y₁,y₂) ∈ eval p₀ (EffectiveFork.quadCode (l,x₀,x₁,x₂)) ∧
      Nat.pair h y₁ ∈ eval p₁ (Nat.pair l x₁) ∧ Nat.pair h y₂ ∈ eval p₂ (Nat.pair l x₂) := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨⟨h, y₀, y₁, y₂⟩, rfl⟩ := EffectiveFork.quadCode.surjective y
    exact ⟨h, y₀, y₁, y₂, (center_graph _ _ _ _ _ _ _ _ _ _ _ _).mp hy⟩
  · rintro ⟨h, y₀, y₁, y₂, hy⟩
    exact ⟨_, (center_graph _ _ _ _ _ _ _ _ _ _ _ _).mpr hy⟩

end CategoricalEssentialIncompleteness.V46.ForkTupleEvaluation
