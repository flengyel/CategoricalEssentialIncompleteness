module

public import CategoricalEssentialIncompleteness.V46ListConstructorPullbacks

/-! # Iteration through the length of a list

A word serves as a counter by applying the same endomorphism once per entry.
Dropping one entry at each step exhausts the word. This gives the termination
bound for the path actions of Appendix A.1.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.StableListAlgebra

variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {A X Y U : D} (L : StableListAlgebra A)

def tail : L.algebra.carrier ⟶ L.algebra.carrier :=
  L.constructorsColimit.desc (BinaryCofan.mk L.algebra.nil prod.snd)

@[simp, reassoc] theorem nil_tail : L.algebra.nil ≫ L.tail = L.algebra.nil :=
  BinaryCofan.IsColimit.inl_desc L.constructorsColimit _ _

@[simp, reassoc] theorem cons_tail : L.algebra.cons ≫ L.tail = prod.snd :=
  BinaryCofan.IsColimit.inr_desc L.constructorsColimit _ _

@[simp] theorem consEntry_tail (a : U ⟶ A) (w : U ⟶ L.algebra.carrier) : L.consEntry a w ≫ L.tail = w := by
  rw [consEntry, Category.assoc, cons_tail, prod.lift_snd]

def iteration (s : X ⟶ X) : X ⨯ L.algebra.carrier ⟶ X :=
  L.parameterFold (𝟙 X) (prod.snd ≫ prod.snd ≫ s)

def iterate (s : X ⟶ X) (x : U ⟶ X) (w : U ⟶ L.algebra.carrier) : U ⟶ X :=
  prod.lift x w ≫ L.iteration s

@[simp] theorem comp_iterate {T : D} (k : T ⟶ U) (s : X ⟶ X) (x w) :
    k ≫ L.iterate s x w = L.iterate s (k ≫ x) (k ≫ w) := by
  simp [iterate, prod.comp_lift_assoc]

@[simp] theorem iterate_empty (s : X ⟶ X) (x : U ⟶ X) : L.iterate s x (L.emptyWord U) = x := by
  have h := congrArg (x ≫ ·) (L.parameterFold_nil (𝟙 X) (prod.snd ≫ prod.snd ≫ s))
  simpa [parameterNil, iterate, iteration, emptyWord, prod.comp_lift_assoc, Category.assoc] using h

theorem iterate_cons (s : X ⟶ X) (x : U ⟶ X) (a : U ⟶ A) (w) :
    L.iterate s x (L.consEntry a w) = L.iterate s x w ≫ s := by
  have h := congrArg (prod.lift x (prod.lift a w) ≫ ·)
    (L.parameterFold_cons (𝟙 X) (prod.snd ≫ prod.snd ≫ s))
  simpa [parameterCons, parameterRec, iterate, iteration, consEntry, prod.comp_lift_assoc,
    prod.lift_map_assoc, Category.assoc] using h

theorem iterate_natural (s : X ⟶ X) (t : Y ⟶ Y) (f : X ⟶ Y) (hf : s ≫ f = f ≫ t)
    (x : U ⟶ X) (w : U ⟶ L.algebra.carrier) :
    L.iterate s x w ≫ f = L.iterate t (x ≫ f) w := by
  have h : L.iterate s (prod.fst : X ⨯ L.algebra.carrier ⟶ _) prod.snd ≫ f =
      L.iterate t (prod.fst ≫ f) prod.snd := by
    apply L.hom_ext_of_nil_cons
    · intro T p
      simp only [← Category.assoc, comp_iterate, prod.lift_fst, prod.lift_snd]
      change L.iterate s p (L.emptyWord T) ≫ f = L.iterate t _ (L.emptyWord T)
      simp
    · intro T p a tail ih
      simp only [← Category.assoc, comp_iterate, prod.lift_fst, prod.lift_snd] at ih ⊢
      change L.iterate s p (L.consEntry a tail) ≫ f = L.iterate t _ (L.consEntry a tail)
      rw [iterate_cons, iterate_cons, Category.assoc, hf, ← Category.assoc, ih]
  simpa [← Category.assoc] using congrArg (prod.lift x w ≫ ·) h

theorem iterate_cons_first (s : X ⟶ X) (x : U ⟶ X) (a : U ⟶ A) (w) :
    L.iterate s x (L.consEntry a w) = L.iterate s (x ≫ s) w := by
  rw [iterate_cons, L.iterate_natural s s s rfl]

@[simp] theorem iterate_id (x : U ⟶ X) (w : U ⟶ L.algebra.carrier) : L.iterate (𝟙 X) x w = x := by
  have h : L.iterate (𝟙 X) (prod.fst : X ⨯ L.algebra.carrier ⟶ _) prod.snd = prod.fst := by
    apply L.hom_ext_of_nil_cons
    · intro T p
      simp only [comp_iterate, prod.lift_fst, prod.lift_snd]
      exact L.iterate_empty (𝟙 X) p
    · intro T p a v ih
      simp only [comp_iterate, prod.lift_fst, prod.lift_snd] at ih ⊢
      change L.iterate (𝟙 X) p (L.consEntry a v) = p
      rw [iterate_cons, ih, Category.comp_id]
  simpa using congrArg (prod.lift x w ≫ ·) h

/-- Dropping as many entries as the word contains leaves the empty word. -/
theorem iterate_tail (w : U ⟶ L.algebra.carrier) : L.iterate L.tail w w = L.emptyWord U := by
  have h : L.iterate L.tail (prod.snd : (⊤_ D) ⨯ L.algebra.carrier ⟶ _) prod.snd = L.emptyWord _ := by
    apply L.hom_ext_of_nil_cons
    · intro T p
      simp only [comp_iterate, prod.lift_snd, comp_emptyWord]
      exact L.iterate_empty L.tail _
    · intro T p a v ih
      simp only [comp_iterate, prod.lift_snd, comp_emptyWord] at ih ⊢
      change L.iterate L.tail (L.consEntry a v) (L.consEntry a v) = L.emptyWord T
      rw [iterate_cons_first, consEntry_tail, ih]
  simpa using congrArg (prod.lift (terminal.from U) w ≫ ·) h

end CategoricalEssentialIncompleteness.V46.StableListAlgebra
