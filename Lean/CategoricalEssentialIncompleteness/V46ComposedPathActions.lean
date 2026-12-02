module

public import CategoricalEssentialIncompleteness.V46PathActionComposition

/-! # Composition of actions on two composable paths -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.InternalGraphPaths
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {E V I U : D} (L : StableListAlgebra E) (M : StableListAlgebra V) {s t : E ⟶ V} {ρ : I ⟶ V}

theorem precompose_compose {Z : D} (k : Z ⟶ U) (p q : U ⟶ paths L M s t)
    (h : p ≫ target L M s t = q ≫ source L M s t) :
    k ≫ compose L M s t p q h = compose L M s t (k ≫ p) (k ≫ q) (by simp [h]) := by
  apply hom_ext L M s t <;> simp

theorem compose_congr {p p' q q' : U ⟶ paths L M s t} (hp : p = p') (hq : q = q') {h h'} :
    compose L M s t p q h = compose L M s t p' q' h' := by subst p'; subst q'; rfl

namespace Action
variable (A : Action s t ρ)

theorem evaluate_congr {p p' : U ⟶ paths L M s t} {i i' : U ⟶ I} (hp : p = p') (hi : i = i') {h h'} :
    evaluate L M A p i h = evaluate L M A p' i' h' := by subst p'; subst i'; rfl

abbrev Chain := pullback (remaining L M (s := s) (t := t) (ρ := ρ) ≫ target L M s t) (source L M s t)

def firstRun (z : U ⟶ Chain L M (s := s) (t := t) (ρ := ρ)) := z ≫ pullback.fst _ _
def firstPath (z : U ⟶ Chain L M (s := s) (t := t) (ρ := ρ)) := firstRun L M z ≫ remaining L M
def firstValue (z : U ⟶ Chain L M (s := s) (t := t) (ρ := ρ)) := firstRun L M z ≫ value L M
def secondPath (z : U ⟶ Chain L M (s := s) (t := t) (ρ := ρ)) := z ≫ pullback.snd _ _

theorem first_source (z : U ⟶ Chain L M (s := s) (t := t) (ρ := ρ)) :
    firstPath L M z ≫ source L M s t = firstValue L M z ≫ ρ := by simp [firstPath, firstValue, remaining_source]

theorem first_target (z : U ⟶ Chain L M (s := s) (t := t) (ρ := ρ)) :
    firstPath L M z ≫ target L M s t = secondPath L M z ≫ source L M s t := by
  simp only [firstPath, firstRun, secondPath, Category.assoc]
  exact congrArg (z ≫ ·) pullback.condition

def joinPath (z : U ⟶ Chain L M (s := s) (t := t) (ρ := ρ)) :=
  compose L M s t (firstPath L M z) (secondPath L M z) (first_target L M z)

def actJoined (z : U ⟶ Chain L M (s := s) (t := t) (ρ := ρ)) : U ⟶ I :=
  evaluate L M A (joinPath L M z) (firstValue L M z) (by simp [joinPath, first_source])

def actInOrder (z : U ⟶ Chain L M (s := s) (t := t) (ρ := ρ)) : U ⟶ I :=
  evaluate L M A (secondPath L M z) (evaluate L M A (firstPath L M z) (firstValue L M z) (first_source L M z))
    (by rw [evaluate_over, first_target])

theorem acts_natural {Z : D} (k : Z ⟶ U) (z : U ⟶ Chain L M (s := s) (t := t) (ρ := ρ)) :
    k ≫ actJoined L M A z = actJoined L M A (k ≫ z) ∧
    k ≫ actInOrder L M A z = actInOrder L M A (k ≫ z) := by
  constructor
  · unfold actJoined joinPath
    rw [comp_evaluate]
    apply evaluate_congr
    · rw [precompose_compose]
      apply compose_congr <;> simp [firstPath, firstRun, secondPath]
    · simp [firstValue, firstRun]
  · unfold actInOrder
    rw [comp_evaluate]
    apply evaluate_congr
    · simp [secondPath]
    · rw [comp_evaluate]
      apply evaluate_congr <;> simp [firstPath, firstRun, firstValue]

/-- Advance on the first path while retaining the second. -/
def advanceFirst : Chain L M (s := s) (t := t) (ρ := ρ) ⟶ Chain L M (s := s) (t := t) (ρ := ρ) :=
  pullback.lift (pullback.fst _ _ ≫ advance L M A) (pullback.snd _ _)
    (by rw [Category.assoc, advance_target]; exact pullback.condition)

theorem firstRun_advance (z : U ⟶ Chain L M (s := s) (t := t) (ρ := ρ)) :
    firstRun L M (z ≫ advanceFirst L M A) = firstRun L M z ≫ advance L M A := by simp [firstRun, advanceFirst]

@[simp] theorem secondPath_advance (z : U ⟶ Chain L M (s := s) (t := t) (ρ := ρ)) :
    secondPath L M (z ≫ advanceFirst L M A) = secondPath L M z := by simp [secondPath, advanceFirst]

theorem advanceFirst_empty (z : U ⟶ Chain L M (s := s) (t := t) (ρ := ρ))
    (h : firstRun L M z ≫ remainingWord L M = L.emptyWord U) : z ≫ advanceFirst L M A = z := by
  apply pullback.hom_ext
  · change firstRun L M _ = firstRun L M z
    rw [firstRun_advance, advance_empty L M A _ h]
  · exact secondPath_advance L M A z

theorem actInOrder_advance (z : U ⟶ Chain L M (s := s) (t := t) (ρ := ρ)) (e : U ⟶ E) (w)
    (h : firstRun L M z ≫ remainingWord L M = L.consEntry e w) :
    actInOrder L M A z = actInOrder L M A (z ≫ advanceFirst L M A) := by
  have hr := actPath_cons L M A (firstRun L M z) e w h
  rw [← advance_cons L M A _ e w h, ← firstRun_advance] at hr
  have he (a : U ⟶ Run L M (s := s) (t := t) ρ) :
      makeRun L M (a ≫ remaining L M) (a ≫ value L M) (by simp [remaining_source]) = a := by
    apply pullback.hom_ext <;> simp [makeRun, remaining, value]
  unfold actInOrder
  apply evaluate_congr L M A (secondPath_advance L M A z).symm
  simpa only [firstPath, firstValue, evaluate, he] using hr

theorem actJoined_advance (z : U ⟶ Chain L M (s := s) (t := t) (ρ := ρ)) (e : U ⟶ E) (w)
    (h : firstRun L M z ≫ remainingWord L M = L.consEntry e w) :
    actJoined L M A z = actJoined L M A (z ≫ advanceFirst L M A) := by
  let r := firstRun L M z
  let p := firstPath L M z
  let q := secondPath L M z
  let i := firstValue L M z
  have hp : p ≫ word L M s t = L.consEntry e w := (Category.assoc _ _ _).trans h
  let v := remainder L M s t p e w hp
  have hv : v ≫ target L M s t = q ≫ source L M s t := (remainder_target _ _ _ _ _ _ _ _).trans (first_target _ _ z)
  let b := z ≫ advanceFirst L M A
  have hb : firstRun L M b = advanceCons L M A r e w h :=
    (firstRun_advance L M A z).trans (advance_cons L M A r e w h)
  have hp' : firstPath L M b = v := by simp [firstPath, hb, advanceCons, r, p, v]
  have he : e ≫ s = i ≫ ρ := (cons_condition L M s t p e w hp).1.trans (first_source _ _ z)
  have hi : firstValue L M b = A.applyEdge e i he := by simp [firstValue, hb, advanceCons, i, r]
  have hq : e ≫ t = (compose L M s t v q hv) ≫ source L M s t := by simp [v]
  have hcomp : joinPath L M z = compose L M s t (e ≫ edgePath L M s t)
      (compose L M s t v q hv) (by simpa using hq) := by
    have hh := compose_assoc L M s t (e ≫ edgePath L M s t) v q (by simp [v]) hv
    apply Eq.trans _ hh
    exact compose_congr L M (edge_remainder L M s t p e w hp).symm rfl
  unfold actJoined
  apply Eq.trans _ ((evaluate_edge_first L M A _ e i he hq).trans _)
  · exact evaluate_congr L M A hcomp rfl
  · apply evaluate_congr L M A _ hi.symm
    apply compose_congr L M hp'.symm
    exact (secondPath_advance L M A z).symm

theorem actJoined_empty (z : U ⟶ Chain L M (s := s) (t := t) (ρ := ρ))
    (h : firstRun L M z ≫ remainingWord L M = L.emptyWord U) :
    actJoined L M A z = actInOrder L M A z := by
  have hw : firstPath L M z ≫ word L M s t = L.emptyWord U := (Category.assoc _ _ _).trans h
  have hj : joinPath L M z = secondPath L M z := by
    apply hom_ext L M s t
    · simpa only [joinPath, compose_source] using (empty_endpoints _ _ _ _ _ hw).trans (first_target _ _ z)
    · simp [joinPath]
    · simp [joinPath, hw]
  unfold actJoined actInOrder
  exact evaluate_congr L M A hj (evaluate_empty L M A _ _ _ hw).symm

theorem actions_agree : actJoined L M A (𝟙 _) = actInOrder L M A (𝟙 _) := by
  let C := Chain L M (s := s) (t := t) (ρ := ρ)
  let w : C ⟶ L.algebra.carrier := pullback.fst _ _ ≫ remainingWord L M
  let d := advanceFirst L M A
  have hd : d ≫ w = w ≫ L.tail := by simp [d, w, advanceFirst, advance_word]
  have invariant (g : ∀ {T : D}, (T ⟶ C) → (T ⟶ I))
      (nat : ∀ {T Z : D} (k : T ⟶ Z) (z : Z ⟶ C), k ≫ g z = g (k ≫ z))
      (hc : ∀ {T : D} (z : T ⟶ C) (e : T ⟶ E) (v) (h : firstRun L M z ≫ remainingWord L M = L.consEntry e v),
        g z = g (z ≫ d)) : d ≫ g (𝟙 C) = g (𝟙 C) := by
    apply L.eq_of_casesOver w
    · intro T z h
      rw [← Category.assoc, nat, nat, Category.comp_id, Category.comp_id]
      exact congrArg (fun k => g k) (advanceFirst_empty L M A z ((Category.assoc _ _ _).trans h))
    · intro T z e v h
      rw [← Category.assoc, nat, nat, Category.comp_id, Category.comp_id]
      exact (hc z e v ((Category.assoc _ _ _).trans h)).symm
  apply L.bounded_induction d w hd
  · exact invariant (actJoined L M A) (fun k z => (acts_natural L M A k z).1) (actJoined_advance L M A)
  · exact invariant (actInOrder L M A) (fun k z => (acts_natural L M A k z).2) (actInOrder_advance L M A)
  · intro T z h
    rw [(acts_natural L M A _ _).1, (acts_natural L M A _ _).2, Category.comp_id]
    exact actJoined_empty L M A z ((Category.assoc _ _ _).trans h)

/-- Acting on a composite is acting first by its first path, then by its second. -/
theorem evaluate_compose (p q : U ⟶ paths L M s t) (i : U ⟶ I)
    (hp : p ≫ source L M s t = i ≫ ρ) (hq : p ≫ target L M s t = q ≫ source L M s t) :
    evaluate L M A (compose L M s t p q hq) i (by simpa using hp) =
    evaluate L M A q (evaluate L M A p i hp) (by rw [evaluate_over]; exact hq.symm) := by
  let a := makeRun L M p i hp
  let z : U ⟶ Chain L M (s := s) (t := t) (ρ := ρ) := pullback.lift a q (by
    simp [a, make_remaining_assoc, hq])
  have h₁ : firstPath L M z = p := by simp [firstPath, firstRun, z, a, remaining, makeRun]
  have h₂ : secondPath L M z = q := by simp [secondPath, z]
  have hᵢ : firstValue L M z = i := by simp [firstValue, firstRun, z, a, value, makeRun]
  have h := congrArg (z ≫ ·) (actions_agree L M A)
  rw [(acts_natural L M A _ _).1, (acts_natural L M A _ _).2, Category.comp_id] at h
  apply Eq.trans _ (h.trans _)
  · exact evaluate_congr L M A (compose_congr L M h₁.symm h₂.symm) hᵢ.symm
  · exact evaluate_congr L M A h₂ (evaluate_congr L M A h₁ hᵢ)

end Action
end CategoricalEssentialIncompleteness.V46.InternalGraphPaths
