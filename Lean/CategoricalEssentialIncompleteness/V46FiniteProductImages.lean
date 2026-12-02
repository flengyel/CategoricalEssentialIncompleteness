module

public import CategoricalEssentialIncompleteness.V46ListAlgebraFunctorComparison

/-! # Generalized elements of preserved finite products

The inverse of the product comparison turns two generalized elements
of image objects into a generalized element of the image of their
product. Projection to either factor recovers the given morphism.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v v' u u'
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.FiniteProductImages
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
variable [HasFiniteLimits C] [HasFiniteLimits D]
variable (K : C ⥤ D) [PreservesFiniteLimits K]
variable {U T : D} {X Y Z A B : C}

def unit (U : D) : U ⟶ K.obj (⊤_ C) := terminal.from U ≫ inv (terminalComparison K)
def pair (x : U ⟶ K.obj X) (y : U ⟶ K.obj Y) : U ⟶ K.obj (X ⨯ Y) :=
  prod.lift x y ≫ inv (prodComparison K X Y)
def applyBinary (f : X ⨯ Y ⟶ Z) (x : U ⟶ K.obj X) (y : U ⟶ K.obj Y) := pair K x y ≫ K.map f

omit [HasFiniteLimits D] in
@[simp, reassoc] theorem pair_fst (x : U ⟶ K.obj X) (y : U ⟶ K.obj Y) : pair K x y ≫ K.map prod.fst = x := by
  simp [pair, inv_prodComparison_map_fst]
omit [HasFiniteLimits D] in
@[simp, reassoc] theorem pair_snd (x : U ⟶ K.obj X) (y : U ⟶ K.obj Y) : pair K x y ≫ K.map prod.snd = y := by
  simp [pair, inv_prodComparison_map_snd]
omit [HasFiniteLimits D] in
@[simp] theorem comp_pair (g : T ⟶ U) (x : U ⟶ K.obj X) (y : U ⟶ K.obj Y) :
    g ≫ pair K x y = pair K (g ≫ x) (g ≫ y) := by simp [pair, prod.comp_lift_assoc]
omit [HasFiniteLimits D] in
@[simp] theorem comp_applyBinary (g : T ⟶ U) (f : X ⨯ Y ⟶ Z) (x : U ⟶ K.obj X) (y : U ⟶ K.obj Y) :
    g ≫ applyBinary K f x y = applyBinary K f (g ≫ x) (g ≫ y) := by simp [applyBinary, ← Category.assoc]

omit [HasFiniteLimits D] in
theorem pair_ext {a b : U ⟶ K.obj (X ⨯ Y)} (h₁ : a ≫ K.map prod.fst = b ≫ K.map prod.fst)
    (h₂ : a ≫ K.map prod.snd = b ≫ K.map prod.snd) : a = b := by
  apply (cancel_mono (prodComparison K X Y)).mp
  apply prod.hom_ext
  · simpa only [Category.assoc, prodComparison_fst] using h₁
  · simpa only [Category.assoc, prodComparison_snd] using h₂

omit [HasFiniteLimits D] in
@[simp] theorem map_lift (k : U ⟶ K.obj A) (f : A ⟶ X) (g : A ⟶ Y) :
    k ≫ K.map (prod.lift f g) = pair K (k ≫ K.map f) (k ≫ K.map g) := by
  apply pair_ext K <;> simp [← K.map_comp]
omit [HasFiniteLimits D] in
@[simp] theorem pair_map (x : U ⟶ K.obj A) (y : U ⟶ K.obj B) (f : A ⟶ X) (g : B ⟶ Y) :
    pair K x y ≫ K.map (prod.map f g) = pair K (x ≫ K.map f) (y ≫ K.map g) := by
  unfold pair
  rw [Category.assoc, prodComparison_inv_natural, ← Category.assoc, prod.lift_map]
@[simp] theorem to_unit (x : U ⟶ K.obj X) : x ≫ K.map (terminal.from X) = unit K U := by
  apply (cancel_mono (terminalComparison K)).mp
  exact terminalIsTerminal.hom_ext _ _

end CategoricalEssentialIncompleteness.V46.FiniteProductImages
