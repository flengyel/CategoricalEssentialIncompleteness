module

public import CategoricalEssentialIncompleteness.V46FiniteProductImages

/-! # The empty word, cons, singleton, and entrywise maps under a list comparison -/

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
variable {K : C ⥤ D} [PreservesFiniteLimits K] {A A' : C} {B B' U : D}
variable {a : K.obj A ≅ B} {b : K.obj A' ≅ B'}
variable {L : StableListAlgebra A} {L' : StableListAlgebra A'} {M : StableListAlgebra B} {M' : StableListAlgebra B'}
variable (c : FunctorComparison K a L.algebra M.algebra) (d : FunctorComparison K b L'.algebra M'.algebra)

abbrev imageNil (K : C ⥤ D) [PreservesFiniteLimits K] (L : StableListAlgebra A) (U : D) :=
  unit K U ≫ K.map L.algebra.nil
abbrev imageCons (K : C ⥤ D) [PreservesFiniteLimits K] (L : StableListAlgebra A) (x : U ⟶ K.obj A)
    (w : U ⟶ K.obj L.algebra.carrier) := applyBinary K L.algebra.cons x w

@[simp, reassoc] theorem imageNil_hom : imageNil K L U ≫ c.words.hom = M.emptyWord U := by
  simp [imageNil, unit, c.nil, StableListAlgebra.emptyWord]
@[simp, reassoc] theorem imageCons_hom (x : U ⟶ K.obj A) (w : U ⟶ K.obj L.algebra.carrier) :
    imageCons K L x w ≫ c.words.hom = M.consEntry (x ≫ a.hom) (w ≫ c.words.hom) := by
  simp [imageCons, applyBinary, FiniteProductImages.pair, c.cons, StableListAlgebra.consEntry, prod.lift_map_assoc]
@[simp, reassoc] theorem empty_inv : M.emptyWord U ≫ c.words.inv = imageNil K L U := by
  apply (cancel_mono c.words.hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, c.imageNil_hom]
@[simp, reassoc] theorem cons_inv (x : U ⟶ B) (w : U ⟶ M.algebra.carrier) :
    M.consEntry x w ≫ c.words.inv = imageCons K L (x ≫ a.inv) (w ≫ c.words.inv) := by
  apply (cancel_mono c.words.hom).mp
  simp

omit [FinitaryExtensive D] in
@[simp, reassoc] theorem imageNil_entries (f : A ⟶ A') :
    imageNil K L U ≫ K.map (L.mapEntries L' f) = imageNil K L' U := by
  simp only [imageNil, Category.assoc, ← K.map_comp, StableListAlgebra.mapEntries_nil]

omit [Regular D] [FinitaryExtensive D] in
@[simp, reassoc] theorem imageCons_entries (f : A ⟶ A') (x : U ⟶ K.obj A) (w : U ⟶ K.obj L.algebra.carrier) :
    imageCons K L x w ≫ K.map (L.mapEntries L' f) = imageCons K L' (x ≫ K.map f) (w ≫ K.map (L.mapEntries L' f)) := by
  simp only [imageCons, applyBinary, Category.assoc, ← K.map_comp, StableListAlgebra.mapEntries_cons]
  rw [K.map_comp, ← Category.assoc, pair_map]

@[reassoc] theorem entries (f : A ⟶ A') (g : B ⟶ B') (hf : K.map f ≫ b.hom = a.hom ≫ g) :
    K.map (L.mapEntries L' f) ≫ d.words.hom = c.words.hom ≫ M.mapEntries M' g := by
  apply (cancel_epi c.words.inv).mp
  rw [Iso.inv_hom_id_assoc]
  let k : M.algebra.carrier ⟶ M'.algebra.carrier := c.words.inv ≫ K.map (L.mapEntries L' f) ≫ d.words.hom
  change k = _
  apply M.algebra.fold_unique M.initial ⟨M'.algebra.carrier, M'.algebra.nil, prod.map g (𝟙 _) ≫ M'.algebra.cons⟩
  · have hn : M.emptyWord (⊤_ D) ≫ k = M'.emptyWord (⊤_ D) := by
      rw [show M.emptyWord (⊤_ D) ≫ k = M.emptyWord _ ≫ c.words.inv ≫ K.map (L.mapEntries L' f) ≫ d.words.hom from rfl,
        empty_inv_assoc c, imageNil_entries_assoc, ← Category.assoc]
      exact imageNil_hom d
    have ht : terminal.from (⊤_ D) = 𝟙 _ := terminalIsTerminal.hom_ext _ _
    simp only [StableListAlgebra.emptyWord, ht, Category.id_comp] at hn
    exact hn
  · have hc : M.consEntry (prod.fst : B ⨯ M.algebra.carrier ⟶ _) prod.snd ≫ k =
        M'.consEntry (prod.fst ≫ g) (prod.snd ≫ k) := by
      simp only [k, cons_inv_assoc c, imageCons_entries_assoc, imageCons_hom d, Category.assoc, hf, Iso.inv_hom_id_assoc]
    change M.algebra.cons ≫ k = prod.map (𝟙 B) k ≫ prod.map g (𝟙 _) ≫ M'.algebra.cons
    rw [prod.map_map_assoc, Category.id_comp, Category.comp_id]
    simp only [StableListAlgebra.consEntry, prod.lift_fst_snd, Category.id_comp] at hc
    have h : prod.lift (prod.fst ≫ g) (prod.snd ≫ k) = prod.map g k := by apply prod.hom_ext <;> simp
    exact hc.trans (congrArg (· ≫ _) h)

@[reassoc] theorem singleton :
    K.map L.singleton ≫ c.words.hom = a.hom ≫ M.singleton := by
  have h : (𝟙 (K.obj A)) ≫ K.map L.singleton = imageCons K L (𝟙 _) (imageNil K L _) := by
    simp only [StableListAlgebra.singleton, K.map_comp, imageCons, applyBinary, imageNil]
    rw [← Category.assoc, map_lift]
    simp [← Category.assoc, to_unit]
  rw [← Category.id_comp (K.map L.singleton), h, imageCons_hom, imageNil_hom]
  simp [StableListAlgebra.singleton, StableListAlgebra.consEntry, StableListAlgebra.emptyWord, prod.comp_lift_assoc]

end CategoricalEssentialIncompleteness.V46.ListAlgebra.FunctorComparison
