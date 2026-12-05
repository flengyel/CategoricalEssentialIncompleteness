module

public import CategoricalEssentialIncompleteness.V46RestrictionSubobjects

/-! # Partial inverses for total monomorphisms under weak choice

In the hypotheses preceding Theorem 4.7, splitting reduces the partial
monicity test to total morphisms. The section supplied by weak choice
then gives both equations for a partial inverse.
-/

@[expose] public section
noncomputable section
universe v u
open CategoryTheory CategoryTheory.RestrictionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46.RestrictionSubobjects
variable {C : Type u} [Category.{v} C] [RestrictionCategory C] [Splits C]

/-- A monomorphism of the total category is monic on its restriction
domain against arbitrary partial morphisms. -/
theorem partialMonoOfTotalMono {A B : Tot C} (m : A ⟶ B) [Mono m] : PartialMono m.hom := by
  apply partial_mono_of_total_tests
  intro W f g hf hg h
  let u : (⟨W⟩ : Tot C) ⟶ A := ⟨f, hf⟩
  let v : (⟨W⟩ : Tot C) ⟶ A := ⟨g, hg⟩
  have huv : u ≫ m = v ≫ m := by
    apply WideSubcategory.hom_ext
    exact h
  exact congrArg (fun k => k.hom ≫ rst m.hom) ((cancel_mono m).mp huv)

/-- Weak choice gives a partial inverse for every total monomorphism. -/
theorem monoInversesOfWeakChoice [WeakChoice C] : MonoInverses C := by
  intro A B m _
  have hm : PartialMono m.hom := partialMonoOfTotalMono m
  obtain ⟨s, hs⟩ := WeakChoice.section_exists m.hom hm
  refine ⟨s, ?_, hs.comp⟩
  have h := hm (m.hom ≫ s) (𝟙 A.obj)
    (by simpa only [Category.assoc, Category.id_comp] using hs.receives)
  simpa only [show rst m.hom = 𝟙 A.obj from m.property, Category.comp_id] using h

end CategoricalEssentialIncompleteness.V46.RestrictionSubobjects
