module

public import CategoricalEssentialIncompleteness.V46ListConstructorPullbacks

/-! # Lifting finite suffixes along a morphism of list objects

A list over a word ending in a given ordered tuple has a unique corresponding
prefix and tuple of entries above it. Appendix A.1 uses this pullback to let
an inference rule act on lists of algebra values.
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

def appendSuffix : (n : ℕ) → L.algebra.carrier ⨯ finitePower A n ⟶ L.algebra.carrier
  | 0 => prod.fst
  | 1 => L.snoc
  | n + 2 => prod.lift
      (prod.lift prod.fst (prod.snd ≫ prod.fst) ≫ appendSuffix (n + 1))
      (prod.snd ≫ prod.snd) ≫ L.snoc

def withSuffix (n : ℕ) (v : U ⟶ L.algebra.carrier) (x : U ⟶ finitePower A n) :
    U ⟶ L.algebra.carrier := prod.lift v x ≫ L.appendSuffix n

@[simp] theorem comp_withSuffix {T : D} (k : T ⟶ U) (n : ℕ) (v x) :
    k ≫ L.withSuffix n v x = L.withSuffix n (k ≫ v) (k ≫ x) := by simp [withSuffix, prod.comp_lift_assoc]

@[simp] theorem withSuffix_zero (v : U ⟶ L.algebra.carrier) (x) : L.withSuffix 0 v x = v := by
  simp [withSuffix, appendSuffix]

theorem withSuffix_one (v : U ⟶ L.algebra.carrier) (x) :
    L.withSuffix 1 v x = prod.lift v x ≫ L.snoc := rfl

theorem withSuffix_succ (n : ℕ) (v : U ⟶ L.algebra.carrier) (x) :
    L.withSuffix (n+2) v x =
      prod.lift (L.withSuffix (n+1) v (x ≫ prod.fst)) (x ≫ prod.snd) ≫ L.snoc := by
  simp [withSuffix, appendSuffix, prod.comp_lift_assoc]

theorem withSuffix_map (b : A ⟶ B) (n : ℕ) (v : U ⟶ L.algebra.carrier) (x) :
    L.withSuffix n v x ≫ L.mapEntries M b =
      M.withSuffix n (v ≫ L.mapEntries M b) (x ≫ finitePowerMap b n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp [withSuffix_one, finitePowerMap, snoc_mapEntries, prod.lift_map_assoc]; rfl
    | succ n =>
      rw [withSuffix_succ, withSuffix_succ, Category.assoc, snoc_mapEntries, prod.lift_map_assoc, ih]
      simp [finitePowerMap]

theorem withSuffix_injective (n : ℕ) (v w : U ⟶ L.algebra.carrier)
    (x y : U ⟶ finitePower A n) (h : L.withSuffix n v x = L.withSuffix n w y) : v = w ∧ x = y := by
  let : Mono L.snoc := FinitaryExtensive.mono_inr_of_isColimit L.snocColimit
  induction n with
  | zero => exact ⟨by simpa using h, terminalIsTerminal.hom_ext _ _⟩
  | succ n ih =>
    cases n with
    | zero =>
      rw [withSuffix_one, withSuffix_one] at h
      have hh := (cancel_mono L.snoc).mp h
      exact ⟨by simpa using congrArg (· ≫ prod.fst) hh, by simpa using congrArg (· ≫ prod.snd) hh⟩
    | succ n =>
      rw [withSuffix_succ, withSuffix_succ] at h
      have hh := (cancel_mono L.snoc).mp h
      have hh₁ := ih _ _ (by simpa using congrArg (· ≫ prod.fst) hh)
      exact ⟨hh₁.1, prod.hom_ext hh₁.2 (by simpa using congrArg (· ≫ prod.snd) hh)⟩

/-- Each finite suffix lifts along an entrywise morphism, with its letters in the given order. -/
theorem withSuffix_lift (b : A ⟶ B) (n : ℕ) (w : U ⟶ L.algebra.carrier)
    (v : U ⟶ M.algebra.carrier) (x : U ⟶ finitePower B n)
    (h : w ≫ L.mapEntries M b = M.withSuffix n v x) :
    ∃ (a : U ⟶ L.algebra.carrier) (y : U ⟶ finitePower A n),
      L.withSuffix n a y = w ∧ a ≫ L.mapEntries M b = v ∧ y ≫ finitePowerMap b n = x := by
  induction n generalizing w with
  | zero =>
    exact ⟨w, terminal.from _, by simp, by simpa using h, terminalIsTerminal.hom_ext _ _⟩
  | succ n ih =>
    let pb := (L.mapEntries_snoc_pullbacks M b).2
    cases n with
    | zero =>
      change U ⟶ B at x
      let k := pb.lift w (prod.lift v x) h
      have hk : k ≫ prod.map (L.mapEntries M b) b = prod.lift v x := pb.lift_snd _ _ _
      refine ⟨k ≫ prod.fst, k ≫ prod.snd, ?_, ?_, ?_⟩
      · have he : k ≫ L.snoc = w := pb.lift_fst w (prod.lift v x) h
        simpa [withSuffix_one] using he
      · simpa using congrArg (· ≫ prod.fst) hk
      · simpa [finitePowerMap] using congrArg (· ≫ prod.snd) hk
    | succ n =>
      rw [withSuffix_succ] at h
      let k := pb.lift w _ h
      have hk : k ≫ prod.map (L.mapEntries M b) b =
          prod.lift (M.withSuffix (n+1) v (x ≫ prod.fst)) (x ≫ prod.snd) := pb.lift_snd _ _ _
      obtain ⟨a,y,ha,hv,hy⟩ := ih (k ≫ prod.fst) (x ≫ prod.fst) (by
        simpa using congrArg (· ≫ prod.fst) hk)
      refine ⟨a, prod.lift y (k ≫ prod.snd), ?_, hv, ?_⟩
      · rw [withSuffix_succ, prod.lift_fst, prod.lift_snd, ha, show prod.lift (k ≫ prod.fst) (k ≫ prod.snd) = k by apply prod.hom_ext <;> simp]
        exact pb.lift_fst _ _ _
      · apply prod.hom_ext
        · simpa [finitePowerMap] using hy
        · simpa [finitePowerMap] using congrArg (· ≫ prod.snd) hk

theorem mapEntries_suffix_pullback (b : A ⟶ B) (n : ℕ) :
    IsPullback (L.appendSuffix n) (prod.map (L.mapEntries M b) (finitePowerMap b n))
      (L.mapEntries M b) (M.appendSuffix n) := by
  refine IsPullback.mk' ?_ ?_ ?_
  · have h := L.withSuffix_map M b n prod.fst prod.snd
    simpa [withSuffix] using h
  · intro T a a' ha _
    have hh := L.withSuffix_injective n (a ≫ prod.fst) (a' ≫ prod.fst) (a ≫ prod.snd)
      (a' ≫ prod.snd) (by simpa [withSuffix] using ha)
    exact prod.hom_ext hh.1 hh.2
  · intro T w vx h
    obtain ⟨a,y,ha,hv,hy⟩ := L.withSuffix_lift M b n w (vx ≫ prod.fst) (vx ≫ prod.snd)
      (by simpa [withSuffix] using h)
    refine ⟨prod.lift a y, ha, prod.hom_ext ?_ ?_⟩
    · simpa using hv
    · simpa using hy

end CategoricalEssentialIncompleteness.V46.StableListAlgebra
