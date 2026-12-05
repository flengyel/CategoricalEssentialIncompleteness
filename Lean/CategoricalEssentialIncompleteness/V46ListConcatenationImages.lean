module

public import CategoricalEssentialIncompleteness.V46ListFunctorOperations

/-! # Images of concatenation and list maps with a parameter -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v v' u u'
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.ListAlgebra.FunctorComparison
open FiniteProductImages
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
variable [Regular C] [FinitaryExtensive C] [Regular D] [FinitaryExtensive D]
variable (K : C ⥤ D) [PreservesFiniteLimits K] {A X P B : C} {T U : D}
variable (L : StableListAlgebra A) (N : StableListAlgebra B)

abbrev imageConcat (w v : U ⟶ K.obj L.algebra.carrier) := applyBinary K L.appendParameterValue v w
abbrev imageMapAt (f : P ⨯ A ⟶ B) (p : U ⟶ K.obj P) (w : U ⟶ K.obj L.algebra.carrier) :=
  applyBinary K (L.mapWithParameter N f) p w

omit [Regular D] [FinitaryExtensive D] [Regular C] [FinitaryExtensive C] [PreservesFiniteLimits K] in
theorem map_comp_at {Y Z : C} (k : U ⟶ K.obj X) (f : X ⟶ Y) (g : Y ⟶ Z) :
    k ≫ K.map (f ≫ g) = (k ≫ K.map f) ≫ K.map g := by rw [K.map_comp, Category.assoc]

omit [FinitaryExtensive D] [FinitaryExtensive C] [Regular D] in
theorem map_binary_at {Y Z F : C} (k : U ⟶ K.obj X) (a : X ⟶ Y) (b : X ⟶ Z) (f : Y ⨯ Z ⟶ F) :
    k ≫ K.map (prod.lift a b ≫ f) = applyBinary K f (k ≫ K.map a) (k ≫ K.map b) := by
  rw [map_comp_at, map_lift]
  rfl

omit [FinitaryExtensive D] in
theorem map_empty_at (k : U ⟶ K.obj X) : k ≫ K.map (L.emptyWord X) = imageNil K L U := by
  change k ≫ K.map (terminal.from X ≫ L.algebra.nil) = _
  rw [map_comp_at, to_unit]

omit [FinitaryExtensive D] [Regular D] in
theorem map_cons_at (k : U ⟶ K.obj X) (x : X ⟶ A) (w : X ⟶ L.algebra.carrier) :
    k ≫ K.map (L.consEntry x w) = imageCons K L (k ≫ K.map x) (k ≫ K.map w) := map_binary_at _ _ _ _ _

omit [FinitaryExtensive D] [Regular D] in
theorem map_concat_at (k : U ⟶ K.obj X) (w v : X ⟶ L.algebra.carrier) :
    k ≫ K.map (L.concat w v) = imageConcat K L (k ≫ K.map w) (k ≫ K.map v) := map_binary_at _ _ _ _ _

omit [FinitaryExtensive D] [Regular D] in
theorem map_parameter_at (f : P ⨯ A ⟶ B) (k : U ⟶ K.obj X) (p : X ⟶ P) (w : X ⟶ L.algebra.carrier) :
    k ≫ K.map (L.mapAt N f p w) = imageMapAt K L N f (k ≫ K.map p) (k ≫ K.map w) := map_binary_at _ _ _ _ _

omit [FinitaryExtensive D] in
@[simp] theorem imageConcat_nil (v : U ⟶ K.obj L.algebra.carrier) : imageConcat K L (imageNil K L U) v = v := by
  have h := congrArg (fun f => v ≫ K.map f) (L.empty_concat (𝟙 L.algebra.carrier))
  simpa only [map_concat_at, map_empty_at, K.map_id, Category.comp_id] using h

omit [FinitaryExtensive D] [Regular D] in
@[simp] theorem imageConcat_cons (x : U ⟶ K.obj A) (w v : U ⟶ K.obj L.algebra.carrier) :
    imageConcat K L (imageCons K L x w) v = imageCons K L x (imageConcat K L w v) := by
  let i := FiniteProductImages.pair K x (FiniteProductImages.pair K w v)
  have h := congrArg (fun f => i ≫ K.map f) (L.cons_concat prod.fst (prod.snd ≫ prod.fst) (prod.snd ≫ prod.snd))
  simpa only [map_concat_at, map_cons_at, map_comp_at, i, pair_fst, pair_snd] using h

omit [FinitaryExtensive D] in
@[simp] theorem imageMapAt_nil (f : P ⨯ A ⟶ B) (p : U ⟶ K.obj P) :
    imageMapAt K L N f p (imageNil K L U) = imageNil K N U := by
  have h := congrArg (fun m => p ≫ K.map m) (L.mapAt_empty N f (𝟙 P))
  simpa only [map_parameter_at, map_empty_at, K.map_id, Category.comp_id] using h

omit [FinitaryExtensive D] [Regular D] in
@[simp] theorem imageMapAt_cons (f : P ⨯ A ⟶ B) (p : U ⟶ K.obj P) (x : U ⟶ K.obj A) (w : U ⟶ K.obj L.algebra.carrier) :
    imageMapAt K L N f p (imageCons K L x w) =
      imageCons K N (applyBinary K f p x) (imageMapAt K L N f p w) := by
  let i := FiniteProductImages.pair K p (FiniteProductImages.pair K x w)
  have h := congrArg (fun m => i ≫ K.map m) (L.mapAt_cons N f prod.fst (prod.snd ≫ prod.fst) (prod.snd ≫ prod.snd))
  simp only [map_parameter_at, map_cons_at, map_comp_at, map_lift, i, pair_fst, pair_snd] at h
  exact h

end CategoricalEssentialIncompleteness.V46.ListAlgebra.FunctorComparison
