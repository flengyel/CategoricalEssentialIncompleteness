module

public import CategoricalEssentialIncompleteness.V46ListConcatenationImages

/-! # Comparison of concatenation and parameterized entrywise relabelling

Both equations follow by induction on the input list in the target
category. The other word or the relabelling parameter remains free.
-/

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
variable {K : C ⥤ D} [PreservesFiniteLimits K] {A A' P : C} {B B' P' U : D}
variable {a : K.obj A ≅ B} {b : K.obj A' ≅ B'}
variable {L : StableListAlgebra A} {N : StableListAlgebra A'} {M : StableListAlgebra B} {O : StableListAlgebra B'}
variable (c : FunctorComparison K a L.algebra M.algebra) (d : FunctorComparison K b N.algebra O.algebra)

@[reassoc] theorem concat (w v : U ⟶ K.obj L.algebra.carrier) :
    imageConcat K L w v ≫ c.words.hom = M.concat (w ≫ c.words.hom) (v ≫ c.words.hom) := by
  have h : imageConcat K L ((prod.snd : K.obj L.algebra.carrier ⨯ M.algebra.carrier ⟶ _) ≫ c.words.inv) prod.fst ≫ c.words.hom =
      M.concat prod.snd (prod.fst ≫ c.words.hom) := by
    apply M.hom_ext_of_nil_cons
    · intro T p
      simp only [← Category.assoc, FiniteProductImages.comp_applyBinary, StableListAlgebra.comp_concat,
        prod.lift_fst, prod.lift_snd]
      change imageConcat K L (M.emptyWord _ ≫ c.words.inv) p ≫ c.words.hom = M.concat (M.emptyWord _) (p ≫ c.words.hom)
      rw [c.empty_inv, imageConcat_nil, StableListAlgebra.empty_concat]
    · intro T p x t ih
      simp only [← Category.assoc, FiniteProductImages.comp_applyBinary, StableListAlgebra.comp_concat,
        prod.lift_fst, prod.lift_snd] at ih ⊢
      change imageConcat K L (M.consEntry x t ≫ c.words.inv) p ≫ c.words.hom = M.concat (M.consEntry x t) (p ≫ c.words.hom)
      rw [c.cons_inv, imageConcat_cons, c.imageCons_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        StableListAlgebra.cons_concat, ih]
  have hh := congrArg (prod.lift v (w ≫ c.words.hom) ≫ ·) h
  simp only [← Category.assoc, FiniteProductImages.comp_applyBinary, StableListAlgebra.comp_concat,
    prod.lift_fst, prod.lift_snd] at hh
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hh
  exact hh

@[reassoc] theorem mapAt (p : K.obj P ≅ P') (f : P ⨯ A ⟶ A') (g : P' ⨯ B ⟶ B')
    (hf : K.map f ≫ b.hom = prodComparison K P A ≫ prod.map p.hom a.hom ≫ g)
    (x : U ⟶ K.obj P) (w : U ⟶ K.obj L.algebra.carrier) :
    imageMapAt K L N f x w ≫ d.words.hom = M.mapAt O g (x ≫ p.hom) (w ≫ c.words.hom) := by
  have hf' {T : D} (z : T ⟶ K.obj P) (y : T ⟶ K.obj A) :
      applyBinary K f z y ≫ b.hom = prod.lift (z ≫ p.hom) (y ≫ a.hom) ≫ g := by
    simp [applyBinary, FiniteProductImages.pair, hf, prod.lift_map_assoc]
  have h : imageMapAt K L N f prod.fst ((prod.snd : K.obj P ⨯ M.algebra.carrier ⟶ _) ≫ c.words.inv) ≫ d.words.hom =
      M.mapAt O g (prod.fst ≫ p.hom) prod.snd := by
    apply M.hom_ext_of_nil_cons
    · intro T z
      simp only [← Category.assoc, FiniteProductImages.comp_applyBinary, StableListAlgebra.comp_mapAt,
        prod.lift_fst, prod.lift_snd]
      change imageMapAt K L N f z (M.emptyWord _ ≫ c.words.inv) ≫ d.words.hom = M.mapAt O g _ (M.emptyWord _)
      rw [c.empty_inv, imageMapAt_nil, d.imageNil_hom, StableListAlgebra.mapAt_empty]
    · intro T z y t ih
      simp only [← Category.assoc, FiniteProductImages.comp_applyBinary, StableListAlgebra.comp_mapAt,
        prod.lift_fst, prod.lift_snd] at ih ⊢
      change imageMapAt K L N f z (M.consEntry y t ≫ c.words.inv) ≫ d.words.hom = M.mapAt O g _ (M.consEntry y t)
      rw [c.cons_inv, imageMapAt_cons, d.imageCons_hom, hf', Category.assoc, Iso.inv_hom_id, Category.comp_id,
        StableListAlgebra.mapAt_cons, ih]
  have hh := congrArg (prod.lift x (w ≫ c.words.hom) ≫ ·) h
  simp only [← Category.assoc, FiniteProductImages.comp_applyBinary, StableListAlgebra.comp_mapAt,
    prod.lift_fst, prod.lift_snd] at hh
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hh
  exact hh

end CategoricalEssentialIncompleteness.V46.ListAlgebra.FunctorComparison
