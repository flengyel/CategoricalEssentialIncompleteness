/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46NumericalTuplesStructure

/-! # Products and parity coproducts on numerical tuples -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoricalEssentialIncompleteness.V46.NumericalTuples

def consTuple : (n : ℕ) → ℕ × Tuple n ≃ Tuple (n+1)
  | 0 => Equiv.prodPUnit ℕ
  | n+1 => Equiv.refl (ℕ × Tuple (n+1))

theorem computable_cons (n : ℕ) :
    Computable (consTuple n) ∧ Computable (consTuple n).symm := by
  cases n with
  | zero => exact ⟨Computable.fst, Computable.id.pair (Computable.const ())⟩
  | succ n => exact ⟨Computable.id, Computable.id⟩

def appendTuple (s : ℕ) : (r : ℕ) → Tuple r × Tuple s ≃ Tuple (s+r)
  | 0 => Equiv.punitProd (Tuple s)
  | r+1 =>
    ((consTuple r).symm.prodCongr (Equiv.refl (Tuple s))).trans
      ((Equiv.prodAssoc ℕ (Tuple r) (Tuple s)).trans
        (((Equiv.refl ℕ).prodCongr (appendTuple s r)).trans (consTuple (s+r))))

theorem computable_append (s r : ℕ) :
    Computable (appendTuple s r) ∧ Computable (appendTuple s r).symm := by
  induction r with
  | zero => exact ⟨Computable.snd, (Computable.const ()).pair Computable.id⟩
  | succ r ih =>
    have first : Computable (fun q : Tuple (r+1) × Tuple s => (consTuple r).symm q.1) :=
      (computable_cons r).2.comp Computable.fst
    have dec : Computable (fun t : Tuple (s+(r+1)) => (consTuple (s+r)).symm t) :=
      (computable_cons (s+r)).2
    have xy : Computable (fun t : Tuple (s+(r+1)) => (appendTuple s r).symm ((consTuple (s+r)).symm t).2) :=
      ih.2.comp (Computable.snd.comp dec)
    have forward := (computable_cons (s+r)).1.comp ((Computable.fst.comp first).pair
      (ih.1.comp ((Computable.snd.comp first).pair Computable.snd)))
    have backward := ((computable_cons r).1.comp
      ((Computable.fst.comp dec).pair (Computable.fst.comp xy))).pair (Computable.snd.comp xy)
    exact ⟨forward.of_eq fun _ => rfl, backward.of_eq fun _ => rfl⟩

def tupleCast {m n : ℕ} (h : m = n) : Tuple m ≃ Tuple n := by
  subst n
  exact Equiv.refl _

theorem computable_tupleCast {m n : ℕ} (h : m = n) :
    Computable (tupleCast h) ∧ Computable (tupleCast h).symm := by
  subst n
  exact ⟨Computable.id, Computable.id⟩

/-- Keep the entries from the first tuple before all entries from the second. -/
def concatenate (r s : ℕ) : Tuple r × Tuple s ≃ Tuple (r+s) :=
  (appendTuple s r).trans (tupleCast (Nat.add_comm s r))

theorem computable_concatenate (r s : ℕ) :
    Computable (concatenate r s) ∧ Computable (concatenate r s).symm :=
  ⟨(computable_tupleCast (Nat.add_comm s r)).1.comp (computable_append s r).1,
    (computable_append s r).2.comp (computable_tupleCast (Nat.add_comm s r)).2⟩

/-- The object has dimension r+s and exactly the concatenations of points in the two carriers. -/
def concatenatedProduct (X Y : Object) : Object where
  dimension := X.dimension + Y.dimension
  support := {z | ((concatenate X.dimension Y.dimension).symm z).1 ∈ X.support ∧
    ((concatenate X.dimension Y.dimension).symm z).2 ∈ Y.support}
  enumerable := (REPred.comp (Computable.fst.comp (computable_concatenate _ _).2) X.enumerable).and
    (REPred.comp (Computable.snd.comp (computable_concatenate _ _).2) Y.enumerable)

def concatenatePoints (X Y : Object) : Point X × Point Y ≃ Point (concatenatedProduct X Y) where
  toFun q := ⟨concatenate _ _ (q.1.val, q.2.val), by
    change (((concatenate _ _).symm (concatenate _ _ (q.1.val,q.2.val))).1 ∈ _) ∧
      (((concatenate _ _).symm (concatenate _ _ (q.1.val,q.2.val))).2 ∈ _)
    simpa only [Equiv.symm_apply_apply] using And.intro q.1.property q.2.property⟩
  invFun z := (⟨((concatenate _ _).symm z.val).1,z.property.1⟩,
    ⟨((concatenate _ _).symm z.val).2,z.property.2⟩)
  left_inv q := by apply Prod.ext <;> apply Subtype.ext <;> simp
  right_inv z := by apply Subtype.ext; exact (concatenate _ _).apply_symm_apply z.val

/-- Project a concatenated tuple onto its first block. -/
def concatenatedFst (X Y : Object) : concatenatedProduct X Y ⟶ X where
  toFun z := ((concatenatePoints X Y).symm z).1
  represented := ⟨_, Computable.fst.comp (computable_concatenate X.dimension Y.dimension).2,
    fun _ => rfl⟩

/-- Project a concatenated tuple onto its second block. -/
def concatenatedSnd (X Y : Object) : concatenatedProduct X Y ⟶ Y where
  toFun z := ((concatenatePoints X Y).symm z).2
  represented := ⟨_, Computable.snd.comp (computable_concatenate X.dimension Y.dimension).2,
    fun _ => rfl⟩

/-- The pairing of two maps concatenates their output tuples on every input. -/
def concatenateMaps {Z X Y : Object} (f : Z ⟶ X) (g : Z ⟶ Y) : Z ⟶ concatenatedProduct X Y where
  toFun z := concatenatePoints X Y (f.toFun z,g.toFun z)
  represented := by
    obtain ⟨p,hp,hf⟩ := f.represented
    obtain ⟨q,hq,hg⟩ := g.represented
    let e := concatenate X.dimension Y.dimension
    refine ⟨fun z => (p z).bind fun x => (q z).map fun y => e (x,y), ?_, ?_⟩
    · have afterLeft := (hq.comp (@Computable.fst (Tuple Z.dimension) (Tuple X.dimension) _ _)).map
        ((computable_concatenate X.dimension Y.dimension).1.comp
          ((Computable.snd.comp Computable.fst).pair Computable.snd)).to₂
      exact hp.bind afterLeft.to₂
    · intro z
      change (p z.val).bind (fun x => (q z.val).map fun y => e (x,y)) =
        Part.some (e ((f.toFun z).val,(g.toFun z).val))
      rw [hf z, Part.bind_some, hg z, Part.map_some]

/-- Universal property of the printed cone, including either dimension zero. -/
def concatenatedIsProduct (X Y : Object) :
    IsLimit (BinaryFan.mk (concatenatedFst X Y) (concatenatedSnd X Y)) :=
  BinaryFan.isLimitMk (fun s => concatenateMaps s.fst s.snd)
    (fun s => (map_eq_iff _ _).mpr fun z => congrArg Prod.fst
      ((concatenatePoints X Y).symm_apply_apply (s.fst.toFun z,s.snd.toFun z)))
    (fun s => (map_eq_iff _ _).mpr fun z => congrArg Prod.snd
      ((concatenatePoints X Y).symm_apply_apply (s.fst.toFun z,s.snd.toFun z)))
    (fun s m hf hg => (map_eq_iff _ _).mpr fun z => by
      apply (concatenatePoints X Y).symm.injective
      exact (Prod.ext ((map_eq_iff _ _).mp hf z) ((map_eq_iff _ _).mp hg z)).trans
        ((concatenatePoints X Y).symm_apply_apply (s.fst.toFun z,s.snd.toFun z)).symm)

open CategoricalEssentialIncompleteness.LocalConnectedness.EnumerableCarriers in
/-- The one-dimensional object of the even and odd tagged codes. -/
def parityCoproduct (X Y : Object) : Object := unary (totalCoproduct (codedObject X) (codedObject Y))

open CategoricalEssentialIncompleteness.LocalConnectedness.EnumerableCarriers

theorem parity_even_mem (X Y : Object) (n : ℕ) :
    2*n ∈ (parityCoproduct X Y).support ↔ n ∈ codedSupport X :=
  mem_coproduct_even _ _ n

theorem parity_odd_mem (X Y : Object) (n : ℕ) :
    2*n+1 ∈ (parityCoproduct X Y).support ↔ n ∈ codedSupport Y :=
  mem_coproduct_odd _ _ n

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def parityCode (X Y : Object) :
    codedObject (parityCoproduct X Y) ≅ totalCoproduct (codedObject X) (codedObject Y) :=
  eqToIso (codedObject_unary _)

def parityInl (X Y : Object) : X ⟶ parityCoproduct X Y :=
  recoverMap (totalInl _ _ ≫ (parityCode X Y).inv)

def parityInr (X Y : Object) : Y ⟶ parityCoproduct X Y :=
  recoverMap (totalInr _ _ ≫ (parityCode X Y).inv)

def parityDesc {X Y Z : Object} (f : X ⟶ Z) (g : Y ⟶ Z) : parityCoproduct X Y ⟶ Z :=
  recoverMap ((parityCode X Y).hom ≫ totalCopair (comparison.map f) (comparison.map g))

theorem map_parityInl (X Y : Object) :
    comparison.map (parityInl X Y) = totalInl _ _ ≫ (parityCode X Y).inv :=
  comparison_recoverMap _

theorem map_parityInr (X Y : Object) :
    comparison.map (parityInr X Y) = totalInr _ _ ≫ (parityCode X Y).inv :=
  comparison_recoverMap _

theorem map_parityDesc {X Y Z : Object} (f : X ⟶ Z) (g : Y ⟶ Z) :
    comparison.map (parityDesc f g) = (parityCode X Y).hom ≫
      totalCopair (comparison.map f) (comparison.map g) :=
  comparison_recoverMap _

theorem underlying_transport_val {A B : Total} (h : A = B)
    (x : {n // n ∈ A.obj.support}) : (underlying.map (eqToHom h) x).val = x.val := by
  subst B
  simp

theorem parityInl_value (X Y : Object) (x : Point X) :
    ((parityInl X Y).toFun x).val = 2 * code X.dimension x.val := by
  calc
    _ = (underlying.map (comparison.map (parityInl X Y)) (pointEquiv X x)).val :=
      (congrArg Subtype.val (comparisonMap_function _ x)).symm
    _ = (underlying.map (totalInl (codedObject X) (codedObject Y)) (pointEquiv X x)).val := by
      rw [map_parityInl, Functor.map_comp_apply]
      exact underlying_transport_val (codedObject_unary (totalCoproduct (codedObject X) (codedObject Y))).symm _
    _ = _ := underlying_inl_val _ _ _

theorem parityInr_value (X Y : Object) (y : Point Y) :
    ((parityInr X Y).toFun y).val = 2 * code Y.dimension y.val + 1 := by
  calc
    _ = (underlying.map (comparison.map (parityInr X Y)) (pointEquiv Y y)).val :=
      (congrArg Subtype.val (comparisonMap_function _ y)).symm
    _ = (underlying.map (totalInr (codedObject X) (codedObject Y)) (pointEquiv Y y)).val := by
      rw [map_parityInr, Functor.map_comp_apply]
      exact underlying_transport_val (codedObject_unary (totalCoproduct (codedObject X) (codedObject Y))).symm _
    _ = _ := underlying_inr_val _ _ _

/-- The coproduct property is preserved by transport through the equality of the coded carriers. -/
def parityIsCoproduct (X Y : Object) : IsColimit (BinaryCofan.mk (parityInl X Y) (parityInr X Y)) :=
  BinaryCofan.isColimitMk (fun s => parityDesc s.inl s.inr)
    (fun s => comparison.map_injective (by
      rw [Functor.map_comp, map_parityInl, map_parityDesc, Category.assoc, Iso.inv_hom_id_assoc]
      exact totalInl_copair (comparison.map s.inl) (comparison.map s.inr)))
    (fun s => comparison.map_injective (by
      rw [Functor.map_comp, map_parityInr, map_parityDesc, Category.assoc, Iso.inv_hom_id_assoc]
      exact totalInr_copair (comparison.map s.inl) (comparison.map s.inr)))
    (fun s m hm0 hm1 => comparison.map_injective (by
      rw [map_parityDesc]
      apply (cancel_epi (parityCode X Y).inv).mp
      rw [Iso.inv_hom_id_assoc]
      apply BinaryCofan.IsColimit.hom_ext (coproductIsColimit (codedObject X) (codedObject Y))
      · change totalInl (codedObject X) (codedObject Y) ≫ _ =
          totalInl (codedObject X) (codedObject Y) ≫ totalCopair (comparison.map s.inl) (comparison.map s.inr)
        rw [totalInl_copair]
        simpa only [Functor.map_comp, map_parityInl, Category.assoc] using congrArg comparison.map hm0
      · change totalInr (codedObject X) (codedObject Y) ≫ _ =
          totalInr (codedObject X) (codedObject Y) ≫ totalCopair (comparison.map s.inl) (comparison.map s.inr)
        rw [totalInr_copair]
        simpa only [Functor.map_comp, map_parityInr, Category.assoc] using congrArg comparison.map hm1))

end
end CategoricalEssentialIncompleteness.V46.NumericalTuples
