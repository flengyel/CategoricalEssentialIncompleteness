module

public import CategoricalEssentialIncompleteness.V46PathActionComposition

/-! # Lists in a slice as paths in the graph of loops

For an alphabet over a base, each letter is a loop at its own base point.
A path therefore stays over one point. Adding a letter to a list appends
that loop to its path. The same description allows an additional parameter
over the base.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.SlicePathLists
open InternalGraphPaths
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {E P Q U : D} (L : StableListAlgebra E) (M : StableListAlgebra P) (p : E ⟶ P) (g : Q ⟶ P)

def vertexAction : Action p p (𝟙 P) := ⟨pullback.fst _ _ ≫ p, Category.comp_id _⟩

/-- The two endpoints of a path of loops coincide. -/
theorem endpoints_eq : source L M p p = target L M p p := by
  let A := vertexAction p
  let X := Action.Run L M (s := p) (t := p) (𝟙 P)
  let w : X ⟶ L.algebra.carrier := Action.remainingWord L M
  let r : X ⟶ paths L M p p := Action.remaining L M
  have hs : Action.advance L M A ≫ r ≫ source L M p p = r ≫ source L M p p := by
    apply L.eq_of_casesOver w
    · intro Z a h
      rw [← Category.assoc, Action.advance_empty L M A a h]
    · intro Z a e u h
      rw [← Category.assoc, Action.advance_cons L M A a e u h]
      simp only [r, Action.advanceCons, Action.make_remaining_assoc, remainder_source]
      simpa only [Category.assoc] using (cons_condition L M p p (a ≫ r) e u ((Category.assoc _ _ _).trans h)).1
  have eq : r ≫ source L M p p = r ≫ target L M p p :=
    L.bounded_induction (Action.advance L M A) w (Action.advance_word L M A) _ _ hs (Action.advance_target L M A)
      (fun a h => by simpa only [Category.assoc] using
        empty_endpoints L M p p (a ≫ r) ((Category.assoc _ _ _).trans h))
  let a := Action.makeRun L M (𝟙 (paths L M p p)) (source L M p p) (ρ := 𝟙 P) (by simp)
  simpa [a, r, Action.make_remaining_assoc] using congrArg (a ≫ ·) eq

/-- The alphabet and paths reindexed along an arbitrary base morphism. -/
abbrev alphabet : Over Q := Over.mk (pullback.fst g p)
abbrev words : Over Q := Over.mk (pullback.fst g (source L M p p))

def pathOf : (words L M p g).left ⟶ paths L M p p := pullback.snd _ _

def empty (x : U ⟶ Q) : U ⟶ (words L M p g).left :=
  pullback.lift x ((x ≫ g) ≫ identityPath L M p p) (by simp)

@[simp, reassoc] theorem empty_parameter (x : U ⟶ Q) : empty L M p g x ≫ (words L M p g).hom = x :=
  pullback.lift_fst _ _ _
@[simp, reassoc] theorem empty_path (x : U ⟶ Q) :
    empty L M p g x ≫ pathOf L M p g = (x ≫ g) ≫ identityPath L M p p := pullback.lift_snd _ _ _

@[reassoc] theorem pathOf_source : pathOf L M p g ≫ source L M p p = (words L M p g).hom ≫ g :=
  pullback.condition.symm

def add (e : U ⟶ E) (w : U ⟶ (words L M p g).left) (h : e ≫ p = (w ≫ (words L M p g).hom) ≫ g) :
    U ⟶ (words L M p g).left := by
  let q := w ≫ pathOf L M p g
  have hc : q ≫ target L M p p = (e ≫ edgePath L M p p) ≫ source L M p p := by
    simpa [q, ← endpoints_eq L M p, pathOf_source, Category.assoc] using h.symm
  exact pullback.lift (w ≫ (words L M p g).hom) (compose L M p p q (e ≫ edgePath L M p p) hc)
    (by simp [q, pathOf_source])

@[simp, reassoc] theorem add_parameter (e : U ⟶ E) (w : U ⟶ (words L M p g).left) (h) :
    add L M p g e w h ≫ (words L M p g).hom = w ≫ (words L M p g).hom := pullback.lift_fst _ _ _

@[reassoc] theorem add_path (e : U ⟶ E) (w : U ⟶ (words L M p g).left) (h) :
    add L M p g e w h ≫ pathOf L M p g = compose L M p p (w ≫ pathOf L M p g) (e ≫ edgePath L M p p)
      (by simp [← endpoints_eq L M p, pathOf_source, h]) := pullback.lift_snd _ _ _

def algebra : ListAlgebra (alphabet p g) where
  carrier := words L M p g
  nil := Over.homMk (empty L M p g (⊤_ (Over Q)).hom) (empty_parameter _ _ _ _ _)
  cons := by
    let Z := alphabet p g ⨯ words L M p g
    let e : Z.left ⟶ (alphabet p g).left := (prod.fst : Z ⟶ alphabet p g).left
    let w : Z.left ⟶ (words L M p g).left := (prod.snd : Z ⟶ words L M p g).left
    have he : e ≫ (alphabet p g).hom = Z.hom := Over.w (prod.fst : Z ⟶ alphabet p g)
    have hw : w ≫ (words L M p g).hom = Z.hom := Over.w (prod.snd : Z ⟶ words L M p g)
    refine Over.homMk (add L M p g (e ≫ pullback.snd g p) w ?_) ((add_parameter _ _ _ _ _ _ _).trans hw)
    change (e ≫ pullback.snd g p) ≫ p = _
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hw]
    exact congrArg (· ≫ g) he

end CategoricalEssentialIncompleteness.V46.SlicePathLists
