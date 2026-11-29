module

public import CategoricalEssentialIncompleteness.V46LogicalComparison
public import CategoricalEssentialIncompleteness.V46RepresentedSubobjectOperationsChecks

/-! # Theorem 4.2 in the ordinary subobject order -/

@[expose] public section

noncomputable section

universe v₁ v₂ u₁ u₂

open CategoryTheory CategoryTheory.RestrictionCategory
open CategoryTheory.Limits (HasZeroMorphisms)
open CategoryTheory.CoprodStruct CategoryTheory.HasCoproducts
open PCategoryStruct (nearProd)

namespace CategoricalEssentialIncompleteness.LocalConnectedness

variable {R : Type u₁} {A : Type u₂} [Category.{v₁} R] [Category.{v₂} A]
variable [PCategoryStruct R] [PCategory R] [RestrictionCategory A]
variable [HasZeroMorphisms R] [RestrictionZero R]
variable [HasZeroMorphisms A] [RestrictionZero A]
variable [CoprodStruct R] [CategoryTheory.HasCoproducts R] [RestrictionCoproducts R]
variable [CoprodStruct A] [CategoryTheory.HasCoproducts A] [RestrictionCoproducts A]
variable [Ranges R] [Ranges A] [BinaryJoins R] [BinaryJoins A]

variable [Regular (V46.RestrictionSubobjects.Tot (SplitObject R))]
variable [FinitaryExtensive (V46.RestrictionSubobjects.Tot (SplitObject R))]

theorem subobject_noncoverage_of_logical_comparison (F : RangeFunctor R A)
    (splittings : ∀ X : SplitObject R, V46.TargetSplitting F X) {U : R}
    (τ : nearProd U U ⟶ U) (hτ : RecursionCategory.IsTuringMorphism τ)
    (b : U ≅ coprod U U) (hU : F.toFunctor.map (𝟙 U) ≠ 0)
    {S : SplitObject R} (θ : (splittingInclusion (C := R)).obj U ⟶ S)
    (hθ : isTotal θ) (ν : S ⟶ S) (tA : Idem S)
    (ht : (V46.chosenSplitRangeFunctor F splittings).mapIdem tA ⊓
      Idem.pull ((V46.chosenSplitRangeFunctor F splittings).toFunctor.map ν)
        ((V46.chosenSplitRangeFunctor F splittings).mapIdem tA) = ⊥)
    (ha0 : F.mapIdem (diagonal0 τ b) ≤
      Idem.pull ((V46.chosenSplitExtensionInclusionIso F splittings).inv.app U ≫
        (V46.chosenSplitExtension F splittings).map θ)
        ((V46.chosenSplitRangeFunctor F splittings).mapIdem tA))
    (ha1 : F.mapIdem (diagonal1 τ b) ≤
      Idem.pull ((V46.chosenSplitExtensionInclusionIso F splittings).inv.app U ≫
        (V46.chosenSplitExtension F splittings).map θ)
        (Idem.pull ((V46.chosenSplitExtension F splittings).map ν)
          ((V46.chosenSplitRangeFunctor F splittings).mapIdem tA)))
    (s : F.toFunctor.obj U ⟶ coprod (F.toFunctor.obj U) (F.toFunctor.obj U))
    (hs0 : Idem.pull s (summand0 (F.toFunctor.obj U) (F.toFunctor.obj U)) =
      Idem.pull ((V46.chosenSplitExtensionInclusionIso F splittings).inv.app U ≫
        (V46.chosenSplitExtension F splittings).map θ)
        (Idem.pull ((V46.chosenSplitExtension F splittings).map ν)
          ((V46.chosenSplitRangeFunctor F splittings).mapIdem tA)))
    (hs1 : Idem.pull s (summand1 (F.toFunctor.obj U) (F.toFunctor.obj U)) =
      Idem.pull ((V46.chosenSplitExtensionInclusionIso F splittings).inv.app U ≫
        (V46.chosenSplitExtension F splittings).map θ)
        ((V46.chosenSplitRangeFunctor F splittings).mapIdem tA))
    (ℓ : U ⟶ coprod U U)
    (hℓ : F.toFunctor.map ℓ = s ≫ (F.comparison U U).hom)
    (hν : isTotal ν) {T : V46.RestrictionSubobjects.Tot (SplitObject R)}
    (m : T ⟶ (⟨S⟩ : V46.RestrictionSubobjects.Tot (SplitObject R))) [Mono m]
    (r : S ⟶ T.obj) (hmr : m.hom ≫ r = 𝟙 T.obj) (hrm : r ≫ m.hom = tA.hom) :
    Subobject.mk m ⊔
      (Subobject.pullback (⟨ν, hν⟩ : (⟨S⟩ : V46.RestrictionSubobjects.Tot (SplitObject R)) ⟶
        ⟨S⟩)).obj (Subobject.mk m) ≠ ⊤ := by
  obtain ⟨_, _, _, _, _, hc⟩ := logical_comparison F splittings τ hτ b hU θ hθ ν tA ht ha0 ha1
    s hs0 hs1 ℓ hℓ
  have he : V46.RestrictionSubobjects.splittingSubobject ⟨S⟩ tA = Subobject.mk m :=
    congrArg Subtype.val (V46.RestrictionSubobjects.representedOrderIso_of_splitting tA m r hmr hrm)
  simpa only [he] using V46.RestrictionSubobjects.theory_subobject_sup_ne_top
    (⟨ν, hν⟩ : (⟨S⟩ : V46.RestrictionSubobjects.Tot (SplitObject R)) ⟶ ⟨S⟩) tA hc

end CategoricalEssentialIncompleteness.LocalConnectedness
