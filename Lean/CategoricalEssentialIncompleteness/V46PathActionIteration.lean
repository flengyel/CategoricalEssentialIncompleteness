module

public import CategoricalEssentialIncompleteness.V46PathDecomposition

/-! # Iterating the action of the edges of an internal path

The remaining path and its input form a state. One step leaves an empty
path in place or acts by its first edge and proceeds with its tail.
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
variable {E X Y : D} (L : StableListAlgebra E) (w : X ⟶ L.algebra.carrier)

theorem eq_of_casesOver (f g : X ⟶ Y)
    (hn : ∀ {U : D} (a : U ⟶ X), a ≫ w = L.emptyWord U → a ≫ f = a ≫ g)
    (hc : ∀ {U : D} (a : U ⟶ X) (e : U ⟶ E) (v : U ⟶ L.algebra.carrier),
      a ≫ w = L.consEntry e v → a ≫ f = a ≫ g) : f = g := by
  apply BinaryCofan.IsColimit.hom_ext (L.casesOver w)
  · apply hn (pullback.fst _ _)
    exact pullback.condition.trans (congrArg (· ≫ L.algebra.nil) (terminalIsTerminal.hom_ext _ _))
  · let k := pullback.snd w L.algebra.cons
    apply hc (pullback.fst _ _) (k ≫ prod.fst) (k ≫ prod.snd)
    simpa [consEntry, k] using pullback.condition (f := w) (g := L.algebra.cons)

end StableListAlgebra
namespace InternalGraphPaths
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {E V I U : D} (L : StableListAlgebra E) (M : StableListAlgebra V) {s t : E ⟶ V} {ρ : I ⟶ V}

structure Action (s t : E ⟶ V) (ρ : I ⟶ V) where
  act : pullback s ρ ⟶ I
  over : act ≫ ρ = pullback.fst _ _ ≫ t

namespace Action
variable (A : Action s t ρ)
include A

def applyEdge (e : U ⟶ E) (i : U ⟶ I) (h : e ≫ s = i ≫ ρ) : U ⟶ I :=
  pullback.lift e i h ≫ A.act

omit [FinitaryExtensive D] in
@[simp, reassoc] theorem applyEdge_over (e : U ⟶ E) (i h) : A.applyEdge e i h ≫ ρ = e ≫ t := by
  simp [applyEdge, A.over]

omit A in
abbrev Run (ρ : I ⟶ V) := pullback (source L M s t) ρ

omit A in
def remaining : Run L M (s := s) (t := t) ρ ⟶ paths L M s t := pullback.fst _ _
omit A in
def value : Run L M (s := s) (t := t) ρ ⟶ I := pullback.snd _ _
omit A in
def remainingWord : Run L M (s := s) (t := t) ρ ⟶ L.algebra.carrier := remaining L M ≫ word L M s t

omit A in
theorem remaining_source : remaining L M (ρ := ρ) ≫ source L M s t = value L M ≫ ρ := pullback.condition
omit A in
def makeRun (p : U ⟶ paths L M s t) (i : U ⟶ I) (h : p ≫ source L M s t = i ≫ ρ) :
    U ⟶ Run L M (s := s) (t := t) ρ := pullback.lift p i h
omit A in
@[simp, reassoc] theorem make_remaining (p : U ⟶ paths L M s t) (i : U ⟶ I) (h : p ≫ source L M s t = i ≫ ρ) :
    makeRun L M p i h ≫ remaining L M = p := pullback.lift_fst _ _ _
omit A in
@[simp, reassoc] theorem make_value (p : U ⟶ paths L M s t) (i : U ⟶ I) (h : p ≫ source L M s t = i ≫ ρ) :
    makeRun L M p i h ≫ value L M = i := pullback.lift_snd _ _ _

def advanceCons (a : U ⟶ Run L M (s := s) (t := t) ρ) (e : U ⟶ E) (w)
    (h : a ≫ remainingWord L M = L.consEntry e w) : U ⟶ Run L M (s := s) (t := t) ρ := by
  let p := a ≫ remaining L M
  have hp : p ≫ word L M s t = L.consEntry e w := (Category.assoc _ _ _).trans h
  have he : e ≫ s = (a ≫ value L M) ≫ ρ := by
    rw [(cons_condition L M s t p e w hp).1, Category.assoc, remaining_source, Category.assoc]
  exact makeRun L M (remainder L M s t p e w hp) (A.applyEdge e (a ≫ value L M) he) (by simp)

def advance : Run L M (s := s) (t := t) ρ ⟶ Run L M (s := s) (t := t) ρ := by
  let f := remainingWord L M (s := s) (t := t) (ρ := ρ)
  let k := pullback.snd f L.algebra.cons
  let a := pullback.fst f L.algebra.cons
  have h : a ≫ f = L.consEntry (k ≫ prod.fst) (k ≫ prod.snd) := by
    simpa [a, k, StableListAlgebra.consEntry] using pullback.condition (f := f) (g := L.algebra.cons)
  exact BinaryCofan.IsColimit.desc (L.casesOver f) (pullback.fst f L.algebra.nil)
    (advanceCons L M A a (k ≫ prod.fst) (k ≫ prod.snd) h)

theorem advance_empty (a : U ⟶ Run L M (s := s) (t := t) ρ)
    (h : a ≫ remainingWord L M = L.emptyWord U) : a ≫ advance L M A = a := by
  let f := remainingWord L M (s := s) (t := t) (ρ := ρ)
  let k := pullback.lift a (terminal.from U) h
  have hk : k ≫ pullback.fst f L.algebra.nil = a := pullback.lift_fst _ _ _
  rw [← hk, Category.assoc]
  exact congrArg (k ≫ ·) (BinaryCofan.IsColimit.inl_desc (L.casesOver f) _ _)

theorem advance_cons (a : U ⟶ Run L M (s := s) (t := t) ρ) (e : U ⟶ E) (w)
    (h : a ≫ remainingWord L M = L.consEntry e w) :
    a ≫ advance L M A = advanceCons L M A a e w h := by
  let f := remainingWord L M (s := s) (t := t) (ρ := ρ)
  let k := pullback.lift a (prod.lift e w) h
  have hk : k ≫ pullback.fst f L.algebra.cons = a := pullback.lift_fst _ _ _
  have hk' : k ≫ pullback.snd f L.algebra.cons = prod.lift e w := pullback.lift_snd _ _ _
  let b := pullback.fst f L.algebra.cons
  let z := pullback.snd f L.algebra.cons
  have hf : b ≫ f = L.consEntry (z ≫ prod.fst) (z ≫ prod.snd) := by
    simpa [b, z, StableListAlgebra.consEntry] using pullback.condition (f := f) (g := L.algebra.cons)
  have hb : b ≫ advance L M A = advanceCons L M A b (z ≫ prod.fst) (z ≫ prod.snd) hf :=
    BinaryCofan.IsColimit.inr_desc (L.casesOver f) _ _
  conv_lhs => rw [← hk, Category.assoc, hb]
  dsimp only [b, z]
  apply pullback.hom_ext
  · rw [Category.assoc]
    change _ ≫ _ ≫ remaining L M = _ ≫ remaining L M
    simp only [advanceCons, make_remaining]
    apply hom_ext L M s t
    · simp only [Category.assoc, remainder_source]
      simp [← Category.assoc, hk']
    · simp only [Category.assoc, remainder_target]
      simp [← Category.assoc, hk]
    · simp only [Category.assoc, remainder_word]
      simp [← Category.assoc, hk']
  · rw [Category.assoc]
    change _ ≫ _ ≫ value L M = _ ≫ value L M
    simp only [advanceCons, make_value, applyEdge]
    rw [← Category.assoc]
    congr 1
    apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd] <;>
      simp [← Category.assoc, hk, hk']

theorem advance_word : advance L M A ≫ remainingWord L M = remainingWord L M ≫ L.tail := by
  apply L.eq_of_casesOver (remainingWord L M)
  · intro U a h
    rw [← Category.assoc, advance_empty L M A a h, ← Category.assoc, h]
    simp [StableListAlgebra.emptyWord]
  · intro U a e w h
    rw [← Category.assoc, advance_cons L M A a e w h, ← Category.assoc, h]
    simp [advanceCons, remainingWord, make_remaining_assoc]

theorem advance_target : advance L M A ≫ remaining L M ≫ target L M s t =
    remaining L M ≫ target L M s t := by
  apply L.eq_of_casesOver (remainingWord L M)
  · intro U a h
    rw [← Category.assoc, advance_empty L M A a h]
  · intro U a e w h
    rw [← Category.assoc, advance_cons L M A a e w h]
    simp [advanceCons, make_remaining_assoc]

/-- Iterate once per edge of the original path. -/
def finish (a : U ⟶ Run L M (s := s) (t := t) ρ) : U ⟶ Run L M (s := s) (t := t) ρ :=
  L.iterate (advance L M A) a (a ≫ remainingWord L M)

theorem finish_empty (a : U ⟶ Run L M (s := s) (t := t) ρ) :
    finish L M A a ≫ remainingWord L M = L.emptyWord U := by
  rw [finish, L.iterate_natural _ _ _ (advance_word L M A), L.iterate_tail]

theorem finish_target (a : U ⟶ Run L M (s := s) (t := t) ρ) :
    finish L M A a ≫ remaining L M ≫ target L M s t = a ≫ remaining L M ≫ target L M s t := by
  rw [finish, L.iterate_natural (advance L M A) (𝟙 _) _ (by simpa using advance_target L M A), L.iterate_id]

/-- Act on the initial value by every edge of the given path. -/
def actPath : Run L M (s := s) (t := t) ρ ⟶ I := finish L M A (𝟙 _) ≫ value L M

end Action
end InternalGraphPaths
end CategoricalEssentialIncompleteness.V46
