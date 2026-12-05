module

public import CategoricalEssentialIncompleteness.V46PathActionIteration

/-! # Extension of an internal graph action to paths

The value on an empty path is its input. A nonempty path acts first by
its first edge, and then by its remaining path. These two equations
determine the extension on every path.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46
namespace StableListAlgebra
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {E X Y : D} (L : StableListAlgebra E)

theorem bounded_induction (d : X ⟶ X) (w : X ⟶ L.algebra.carrier)
    (hw : d ≫ w = w ≫ L.tail) (f g : X ⟶ Y) (hf : d ≫ f = f) (hg : d ≫ g = g)
    (hn : ∀ {U : D} (a : U ⟶ X), a ≫ w = L.emptyWord U → a ≫ f = a ≫ g) : f = g := by
  let k := L.iterate d (𝟙 X) w
  have hk : k ≫ w = L.emptyWord X := by
    rw [show k = L.iterate d (𝟙 X) w from rfl, L.iterate_natural d L.tail w hw, Category.id_comp, L.iterate_tail]
  have eq (h : X ⟶ Y) (hh : d ≫ h = h) : k ≫ h = h := by
    rw [show k = L.iterate d (𝟙 X) w from rfl, L.iterate_natural d (𝟙 Y) h (by simpa using hh),
      L.iterate_id, Category.id_comp]
  exact (eq f hf).symm.trans ((hn k hk).trans (eq g hg))

end StableListAlgebra
namespace InternalGraphPaths.Action
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {E V I U : D} (L : StableListAlgebra E) (M : StableListAlgebra V) {s t : E ⟶ V} {ρ : I ⟶ V}
variable (A : Action s t ρ)

theorem comp_finish {T : D} (k : T ⟶ U) (a : U ⟶ Run L M (s := s) (t := t) ρ) :
    k ≫ finish L M A a = finish L M A (k ≫ a) := by simp [finish]

theorem comp_actPath (a : U ⟶ Run L M (s := s) (t := t) ρ) :
    a ≫ actPath L M A = finish L M A a ≫ value L M := by
  rw [actPath, ← Category.assoc, comp_finish, Category.comp_id]

theorem actPath_over : actPath L M A ≫ ρ = remaining L M ≫ target L M s t := by
  let k := finish L M A (𝟙 _)
  have h : (k ≫ remaining L M) ≫ word L M s t = L.emptyWord _ :=
    (Category.assoc _ _ _).trans (finish_empty L M A _)
  have he := empty_endpoints L M s t (k ≫ remaining L M) h
  change (k ≫ value L M) ≫ ρ = _
  rw [Category.assoc, ← remaining_source L M (s := s) (t := t), ← Category.assoc,
    he, Category.assoc, finish_target, Category.id_comp]

theorem actPath_empty (a : U ⟶ Run L M (s := s) (t := t) ρ)
    (h : a ≫ remainingWord L M = L.emptyWord U) : a ≫ actPath L M A = a ≫ value L M := by
  rw [comp_actPath, finish, h, L.iterate_empty]

theorem actPath_cons (a : U ⟶ Run L M (s := s) (t := t) ρ) (e : U ⟶ E) (w)
    (h : a ≫ remainingWord L M = L.consEntry e w) :
    a ≫ actPath L M A = advanceCons L M A a e w h ≫ actPath L M A := by
  let b := advanceCons L M A a e w h
  have hb : b ≫ remainingWord L M = w := by
    simp [b, advanceCons, remainingWord, make_remaining_assoc]
  rw [comp_actPath, comp_actPath, finish, finish, h, L.iterate_cons_first, advance_cons L M A a e w h, hb]

theorem actPath_unique (k : Run L M (s := s) (t := t) ρ ⟶ I)
    (he : ∀ {Z : D} (a : Z ⟶ Run L M (s := s) (t := t) ρ), a ≫ remainingWord L M = L.emptyWord Z →
      a ≫ k = a ≫ value L M)
    (hc : ∀ {Z : D} (a : Z ⟶ Run L M (s := s) (t := t) ρ) (e : Z ⟶ E) (w)
      (h : a ≫ remainingWord L M = L.consEntry e w), a ≫ k = advanceCons L M A a e w h ≫ k) :
    k = actPath L M A := by
  have invariant (f : Run L M (s := s) (t := t) ρ ⟶ I)
      (hs : ∀ {Z : D} (a : Z ⟶ Run L M (s := s) (t := t) ρ) (e : Z ⟶ E) (w)
        (h : a ≫ remainingWord L M = L.consEntry e w), a ≫ f = advanceCons L M A a e w h ≫ f) :
      advance L M A ≫ f = f := by
    apply L.eq_of_casesOver (remainingWord L M)
    · intro Z a h
      rw [← Category.assoc, advance_empty L M A a h]
    · intro Z a e w h
      rw [← Category.assoc, advance_cons L M A a e w h, ← hs a e w h]
  exact L.bounded_induction (advance L M A) (remainingWord L M) (advance_word L M A)
    k (actPath L M A) (invariant k hc) (invariant _ (actPath_cons L M A))
    (fun a h => (he a h).trans (actPath_empty L M A a h).symm)

end InternalGraphPaths.Action
end CategoricalEssentialIncompleteness.V46
