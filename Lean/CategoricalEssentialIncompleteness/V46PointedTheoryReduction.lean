/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46EmptySpans
public import CategoricalEssentialIncompleteness.V46TotalDomainPullback
public import CategoricalEssentialIncompleteness.V46AssociatedIncompleteness
public import CategoricalEssentialIncompleteness.V46PropositionalAssociatedIncompleteness

/-! # A point of the initial theory in the reduction of Theorem 5.3

For an extension of theories the inclusion carries a point of the starting
theorem object to a point at which the extension's constant families can
be evaluated.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits CategoryTheory.RestrictionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46
open RestrictionSubobjects

variable {C : Type u} [Category.{v} C] [PCategoryStruct C] [PCategory C] [Splits C]
variable [Regular (Tot C)] [FinitaryExtensive (Tot C)] (m : MonoInverses C) {X Z : Tot C}
local notation "Insep" => @Inseparable C _ _ (zerosOfMonoInverses m) (restrictionZeroOfMonoInverses m)
  (domainJoins m) X.obj

namespace AssociatedCategory

theorem extension_inseparable_of_domains {S : Tot C} (a b : Idem X.obj) (hab : Insep a b)
    (θ : X ⟶ S) (ν : S ⟶ S) (T U : Subobject S)
    (ha : a ≤ Idem.pull θ.hom (domain m T))
    (hb : b ≤ Idem.pull θ.hom (Idem.pull ν.hom (domain m T)))
    (htu : T ≤ U) (hu : U ⊓ (Subobject.pullback ν).obj U = ⊥) :
    SubobjectInseparable U ((Subobject.pullback ν).obj U) := by
  let _ := zerosOfMonoInverses m
  let _ := restrictionZeroOfMonoInverses m
  let _ := domainJoins m
  obtain ⟨A, rfl⟩ := domain_surjective m X a
  obtain ⟨B, rfl⟩ := domain_surjective m X b
  rw [← domain_total_pullback] at ha
  rw [← domain_total_pullback, ← domain_total_pullback] at hb
  exact extension_inseparable A B ((inseparable_iff m A B).mp hab) θ ν T U
    ((domain_le_iff m _ _).mp ha) ((domain_le_iff m _ _).mp hb) htu hu

open AssociatedClosedTheories
variable {V : Tot C} (P : FirstOrderPresentation V)
variable (Q : (U : Tot C) → AssociatedClosedTheories.SliceProofs P U) (hQ : ∀ U W, IsInitial (Q U W))

/-- The first-order reduction at a point of the starting theory. -/
theorem associated_reduction_at_point (a b : Idem X.obj) (hab : Insep a b)
    (θ : X ⟶ P.syntaxData.sentenceObject) (T U : P.Theories)
    (ha : a ≤ Idem.pull θ.hom (domain m T.val))
    (hb : b ≤ Idem.pull θ.hom (Idem.pull P.syntaxData.sentenceNegation.hom (domain m T.val)))
    (htu : T.val ≤ U.val) (hu : P.Consistent U.val) (point : Z ⟶ (T.val : Tot C))
    (hZ : IsTerminal Z) :
    AssociatedClosedTheories.EssentiallyIncomplete P (U.val : Tot C) (Q (U.val : Tot C))
        (constantTheory P (U.val : Tot C) (Q (U.val : Tot C)) (hQ (U.val : Tot C)) U) ∧
      ¬ RestrictionRetraction.HasTotalExtension
        ((PartialSliceTheoryFamilies.constantFunctor m (U.val : Tot C)).map
          (theoryDecision m P U.val hu)) := by
  let pointU := point ≫ Subobject.ofLE T.val U.val htu
  have h := associated_incompleteness_at_point m P Q hQ hZ U hu pointU
  have hi := extension_inseparable_of_domains m a b hab θ P.syntaxData.sentenceNegation T.val U.val
    ha hb htu hu
  exact ⟨h.1.mp ⟨hu, fun W huw hw =>
    SliceInseparability.noncoverage P.syntaxData.sentenceNegation U.val hi W.val huw hw⟩, h.2.2.mp hi⟩

end AssociatedCategory

namespace PropositionalAssociatedIncompleteness
open PropositionalRuleComparison PropositionalClosureTransfer PropositionalSchemeTransport
variable {S : Tot C} (n : S ⟶ S) (i : S ⨯ S ⟶ S) (P : Proofs n i) (hP : ∀ A, IsInitial (P A))
variable (Q : (U : Tot C) → SliceProofs n i U) (hQ : ∀ U W, IsInitial (Q U W))
local instance (U : Tot C) : Regular (Over U) := RegularSlices.regular U
local instance (U : Tot C) : FinitaryExtensive (Over U) := RegularSlices.finitaryExtensive U
local instance (U : Tot C) : PreservesFiniteLimits (constantFamilyFunctor U) :=
  SliceBaseChangeGeometry.constant_preservesFiniteLimits U

include hP in
/-- The propositional reduction at a point of the starting theory. -/
theorem associated_reduction_at_point (a b : Idem X.obj) (hab : Insep a b)
    (θ : X ⟶ S) (T U : Theory n i P) (ha : a ≤ Idem.pull θ.hom (domain m T.val))
    (hb : b ≤ Idem.pull θ.hom (Idem.pull n.hom (domain m T.val))) (htu : T.val ≤ U.val)
    (hu : Consistent n U.val) (point : Z ⟶ (T.val : Tot C)) (hZ : IsTerminal Z) :
    EssentiallyIncomplete ((constantFamilyFunctor (U.val : Tot C)).map n)
      (implication (constantFamilyFunctor (U.val : Tot C)) i) (Q _)
      (constantTheory n i P _ (Q _) (hQ _) U) ∧
      ¬ RestrictionRetraction.HasTotalExtension (familyDecision m n i P U hu) := by
  let pointU := point ≫ Subobject.ofLE T.val U.val htu
  have h := associated_incompleteness_at_point m n i P hP Q hQ hZ U hu pointU
  have hi := AssociatedCategory.extension_inseparable_of_domains m a b hab θ n T.val U.val ha hb htu hu
  exact ⟨h.1.mp ⟨hu, fun W huw hw => SliceInseparability.noncoverage n U.val hi W.val huw hw⟩,
    h.2.2.mp hi⟩

end PropositionalAssociatedIncompleteness
end CategoricalEssentialIncompleteness.V46
