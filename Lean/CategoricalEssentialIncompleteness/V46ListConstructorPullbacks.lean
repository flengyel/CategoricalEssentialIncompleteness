module

public import CategoricalEssentialIncompleteness.V46InternalPathComposition

/-! # Pullbacks of the list constructors in Appendix A.1

Reversal transports the nil and cons decomposition to the decomposition by
last entry. The latter gives the unique lift of each finite suffix used in
the action of an inference algebra on lists.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.StableListAlgebra

variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {A B U : D} (L : StableListAlgebra A) (M : StableListAlgebra B)

def constructorIso : (⊤_ D) ⨿ (A ⨯ L.algebra.carrier) ≅ L.algebra.carrier :=
  letI : IsIso L.algebra.asAlgebra.str := Endofunctor.Algebra.Initial.str_isIso L.initial
  asIso L.algebra.asAlgebra.str

@[simp, reassoc] theorem inl_constructorIso : coprod.inl ≫ L.constructorIso.hom = L.algebra.nil :=
  coprod.inl_desc _ _
@[simp, reassoc] theorem inr_constructorIso : coprod.inr ≫ L.constructorIso.hom = L.algebra.cons :=
  coprod.inr_desc _ _

/-- Every list is empty or uniquely a head followed by a tail. -/
def constructorsColimit : IsColimit (BinaryCofan.mk L.algebra.nil L.algebra.cons) :=
  (coprodIsCoprod (⊤_ D) (A ⨯ L.algebra.carrier)).ofIsoColimit
    (BinaryCofan.ext L.constructorIso (by simp) (by simp))

/-- Append one entry at the end of a list. -/
def snoc : L.algebra.carrier ⨯ A ⟶ L.algebra.carrier :=
  L.concat prod.fst (prod.snd ≫ L.singleton)

def reverseAlgebra : ListAlgebra A :=
  ⟨L.algebra.carrier, L.algebra.nil, L.concat prod.snd (prod.fst ≫ L.singleton)⟩

def reverse : L.algebra.carrier ⟶ L.algebra.carrier :=
  L.algebra.fold L.initial (reverseAlgebra L)

@[simp, reassoc] theorem nil_reverse : L.algebra.nil ≫ L.reverse = L.algebra.nil :=
  L.algebra.fold_nil L.initial (reverseAlgebra L)

@[reassoc] theorem cons_reverse : L.algebra.cons ≫ L.reverse =
    prod.map (𝟙 A) L.reverse ≫ L.concat prod.snd (prod.fst ≫ L.singleton) :=
  L.algebra.fold_cons L.initial (reverseAlgebra L)

@[simp] theorem empty_reverse : L.emptyWord U ≫ L.reverse = L.emptyWord U := by simp [emptyWord]

@[simp] theorem consEntry_reverse (a : U ⟶ A) (w : U ⟶ L.algebra.carrier) :
    L.consEntry a w ≫ L.reverse = L.concat (w ≫ L.reverse) (a ≫ L.singleton) := by
  simp [consEntry, cons_reverse]

@[simp, reassoc] theorem singleton_reverse : L.singleton ≫ L.reverse = L.singleton := by
  have h : L.singleton = L.consEntry (𝟙 A) (L.emptyWord A) := rfl
  rw [h, consEntry_reverse, empty_reverse, empty_concat, Category.id_comp, ← h]

theorem concat_reverse (v w : U ⟶ L.algebra.carrier) :
    L.concat v w ≫ L.reverse = L.concat (w ≫ L.reverse) (v ≫ L.reverse) := by
  have h : L.concat (prod.snd : U ⨯ L.algebra.carrier ⟶ _) (prod.fst ≫ w) ≫ L.reverse =
      L.concat (prod.fst ≫ w ≫ L.reverse) (prod.snd ≫ L.reverse) := by
    apply L.hom_ext_of_nil_cons
    · intro T p
      simp only [← Category.assoc, comp_concat, prod.lift_snd, prod.lift_fst]
      change L.concat (L.emptyWord T) _ ≫ L.reverse = L.concat _ (L.emptyWord T ≫ L.reverse)
      rw [empty_concat, empty_reverse, concat_empty]
    · intro T p a t ih
      simp only [← Category.assoc, comp_concat, prod.lift_snd, prod.lift_fst] at ih ⊢
      change L.concat (L.consEntry a t) _ ≫ L.reverse = L.concat _ (L.consEntry a t ≫ L.reverse)
      rw [cons_concat, consEntry_reverse, consEntry_reverse, ih, concat_assoc]
  simpa [← Category.assoc] using congrArg (prod.lift (𝟙 U) v ≫ ·) h

@[reassoc] theorem reverse_reverse : L.reverse ≫ L.reverse = 𝟙 _ := by
  have h : (prod.snd : (⊤_ D) ⨯ L.algebra.carrier ⟶ _) ≫ L.reverse ≫ L.reverse = prod.snd := by
    apply L.hom_ext_of_nil_cons
    · intro T p
      simp [nil_reverse_assoc]
    · intro T p a t ih
      simp only [← Category.assoc, prod.lift_snd] at ih ⊢
      change (L.consEntry a t ≫ L.reverse) ≫ L.reverse = L.consEntry a t
      rw [consEntry_reverse, concat_reverse, Category.assoc a, singleton_reverse, ih, singleton_concat]
  simpa using congrArg (prod.lift (terminal.from _) (𝟙 _) ≫ ·) h

def reverseIso : L.algebra.carrier ≅ L.algebra.carrier :=
  ⟨L.reverse, L.reverse, L.reverse_reverse, L.reverse_reverse⟩

@[simp, reassoc] theorem reverse_mapEntries (b : A ⟶ B) :
    L.reverse ≫ L.mapEntries M b = L.mapEntries M b ≫ M.reverse := by
  have h : (prod.snd : (⊤_ D) ⨯ L.algebra.carrier ⟶ _) ≫ L.reverse ≫ L.mapEntries M b =
      prod.snd ≫ L.mapEntries M b ≫ M.reverse := by
    apply L.hom_ext_of_nil_cons
    · intro T p
      simp [nil_reverse_assoc, mapEntries_nil_assoc]
    · intro T p a w ih
      simp only [← Category.assoc, prod.lift_snd] at ih ⊢
      change (L.consEntry a w ≫ L.reverse) ≫ L.mapEntries M b =
        (L.consEntry a w ≫ L.mapEntries M b) ≫ M.reverse
      rw [consEntry_reverse, concat_mapEntries, cons_mapEntries, consEntry_reverse, ih]
      simp
  simpa using congrArg (prod.lift (terminal.from _) (𝟙 _) ≫ ·) h

@[simp, reassoc] theorem snoc_mapEntries (b : A ⟶ B) :
    L.snoc ≫ L.mapEntries M b = prod.map (L.mapEntries M b) b ≫ M.snoc := by
  simp [snoc, concat_mapEntries]

def swapReverse : A ⨯ L.algebra.carrier ≅ L.algebra.carrier ⨯ A :=
  prod.mapIso (Iso.refl A) L.reverseIso ≪≫ prod.braiding _ _

theorem swapReverse_snoc : (swapReverse L).hom ≫ L.snoc = L.algebra.cons ≫ L.reverse := by
  simp [swapReverse, snoc, cons_reverse, reverseIso]

/-- Every list is empty or uniquely a prefix followed by its last entry. -/
def snocColimit : IsColimit (BinaryCofan.mk L.algebra.nil L.snoc) :=
  BinaryCofan.isColimitMk
    (fun c => L.reverse ≫ L.constructorsColimit.desc
      (BinaryCofan.mk c.inl ((swapReverse L).hom ≫ c.inr)))
    (by intro c; rw [nil_reverse_assoc]; exact BinaryCofan.IsColimit.inl_desc L.constructorsColimit _ _)
    (by
      intro c
      apply (cancel_epi (swapReverse L).hom).mp
      rw [← Category.assoc, ← Category.assoc, swapReverse_snoc]
      simp only [Category.assoc, L.reverse_reverse_assoc]
      exact BinaryCofan.IsColimit.inr_desc L.constructorsColimit _ _)
    (by
      intro c m h₀ h₁
      apply (cancel_epi L.reverseIso.hom).mp
      change L.reverse ≫ m = L.reverse ≫ L.reverse ≫ _
      rw [← Category.assoc, L.reverse_reverse, Category.id_comp]
      apply BinaryCofan.IsColimit.hom_ext L.constructorsColimit
      · change L.algebra.nil ≫ L.reverse ≫ m = L.algebra.nil ≫ _
        rw [nil_reverse_assoc]; exact h₀.trans (BinaryCofan.IsColimit.inl_desc L.constructorsColimit _ _).symm
      · change L.algebra.cons ≫ L.reverse ≫ m = L.algebra.cons ≫ _
        rw [← Category.assoc, ← swapReverse_snoc, Category.assoc, h₁]
        exact (BinaryCofan.IsColimit.inr_desc L.constructorsColimit _ _).symm)

/-- Entrywise application preserves and reflects each step of suffix decomposition. -/
theorem mapEntries_snoc_pullbacks (b : A ⟶ B) :
    IsPullback L.algebra.nil (𝟙 (⊤_ D)) (L.mapEntries M b) M.algebra.nil ∧
    IsPullback L.snoc (prod.map (L.mapEntries M b) b) (L.mapEntries M b) M.snoc :=
  ((BinaryCofan.isVanKampen_iff _).mp
    (FinitaryExtensive.vanKampen _ M.snocColimit) (BinaryCofan.mk L.algebra.nil L.snoc)
    (𝟙 _) (prod.map (L.mapEntries M b) b) (L.mapEntries M b)
    (by simp) (L.snoc_mapEntries M b).symm).mp ⟨L.snocColimit⟩

end CategoricalEssentialIncompleteness.V46.StableListAlgebra
