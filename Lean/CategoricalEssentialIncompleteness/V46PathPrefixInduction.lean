module

public import CategoricalEssentialIncompleteness.V46PathPrefixes

/-! # Induction on the bounded prefixes of a path -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
namespace StableListAlgebra
variable {E I Y U : D} (L : StableListAlgebra E)

theorem iterate_invariant (d : I ⟶ I) (f g : I ⟶ Y)
    (step : ∀ {Z : D} (z : Z ⟶ I), z ≫ f = z ≫ g → (z ≫ d) ≫ f = (z ≫ d) ≫ g)
    (i : U ⟶ I) (w : U ⟶ L.algebra.carrier) (hi : i ≫ f = i ≫ g) :
    L.iterate d i w ≫ f = L.iterate d i w ≫ g := by
  let j := equalizer.ι f g
  let d' := equalizer.lift (j ≫ d) (step j (equalizer.condition f g))
  let i' := equalizer.lift i hi
  have h : L.iterate d' i' w ≫ j = L.iterate d i w :=
    (L.iterate_natural d' d j (equalizer.lift_ι _ _) i' w).trans (congrArg (fun x => L.iterate d x w) (equalizer.lift_ι _ _))
  rw [← h, Category.assoc, Category.assoc, equalizer.condition]

end StableListAlgebra
namespace InternalGraphPaths
open Action
variable {E V U Y : D} (L : StableListAlgebra E) (M : StableListAlgebra V) (N : StableListAlgebra (⊤_ D)) (s t : E ⟶ V)
local notation "H" => paths L M s t
local notation "A" => compositionAction L M s t
local notation "T" => Run L M (s := s) (t := t) (target L M s t)

theorem stage_composite (p : U ⟶ H) (k : U ⟶ N.algebra.carrier) :
    compositeRun L M s t (prefixStage L M N s t p k) = p := by
  let a := initialPrefix L M s t p
  have h := N.iterate_natural (advance L M (A)) (𝟙 _) (actPath L M (A))
    ((advance_actPath L M (A)).trans (Category.comp_id _).symm) a k
  rw [N.iterate_id] at h
  have hf : a ≫ actPath L M (A) = p := by
    change evaluate L M (A) p ((p ≫ source L M s t) ≫ identityPath L M s t) _ = _
    rw [evaluate_compositionAction, identity_compose]
  change compositeRun L M s t (N.iterate _ a k) = _
  rw [compositionAction_path, comp_compositeRun, Category.comp_id] at h
  rw [compositionAction_path] at hf
  exact h.trans hf

include N in
theorem prefix_induction (f g : H ⟶ Y)
    (unit : identityPath L M s t ≫ f = identityPath L M s t ≫ g)
    (append : ∀ {Z : D} (b : Z ⟶ H) (e : Z ⟶ E) (h : b ≫ target L M s t = (e ≫ edgePath L M s t) ≫ source L M s t),
      b ≫ f = b ≫ g → compose L M s t b (e ≫ edgePath L M s t) h ≫ f = compose L M s t b (e ≫ edgePath L M s t) h ≫ g) :
    f = g := by
  let r := value L M (s := s) (t := t) (ρ := target L M s t)
  let w := remainingWord L M (s := s) (t := t) (ρ := target L M s t)
  have step : ∀ {Z : D} (z : Z ⟶ T), z ≫ r ≫ f = z ≫ r ≫ g →
      (z ≫ advance L M (A)) ≫ r ≫ f = (z ≫ advance L M (A)) ≫ r ≫ g := by
    intro Z z hz
    apply L.eq_of_casesOver (z ≫ w)
    · intro W k hk
      have he : (k ≫ z) ≫ w = L.emptyWord W := (Category.assoc ..).trans hk
      have hh := advance_empty L M (A) (k ≫ z) he
      have heq : (k ≫ z) ≫ r ≫ f = (k ≫ z) ≫ r ≫ g := by simpa only [Category.assoc] using congrArg (k ≫ ·) hz
      simpa only [Category.assoc] using (congrArg (· ≫ r ≫ f) hh).trans (heq.trans (congrArg (· ≫ r ≫ g) hh).symm)
    · intro W k e v hv
      have he : (k ≫ z) ≫ w = L.consEntry e v := (Category.assoc ..).trans hv
      have hh : k ≫ z ≫ r ≫ f = k ≫ z ≫ r ≫ g := congrArg (k ≫ ·) hz
      have h₂ : ((k ≫ z) ≫ r) ≫ f = ((k ≫ z) ≫ r) ≫ g := by simpa only [Category.assoc] using hh
      have hc : ((k ≫ z) ≫ remaining L M (ρ := target L M s t)) ≫ word L M s t = L.consEntry e v := (Category.assoc ..).trans he
      have hend : e ≫ s = ((k ≫ z) ≫ r) ≫ target L M s t :=
        (cons_condition L M s t _ e v hc).1.trans ((Category.assoc ..).trans
          ((congrArg ((k ≫ z) ≫ ·) (remaining_source L M (s := s) (t := t) (ρ := target L M s t))).trans (Category.assoc ..).symm))
      have hs : (k ≫ z) ≫ advance L M (A) ≫ r = (A).applyEdge e ((k ≫ z) ≫ r) hend := by
        rw [← Category.assoc, advance_cons L M (A) _ e v he]
        exact make_value L M _ _ _
      rw [compositionAction_apply] at hs
      simpa only [Category.assoc] using (congrArg (· ≫ f) hs).trans ((append _ _ _ h₂).trans (congrArg (· ≫ g) hs).symm)
  let p := 𝟙 (H)
  let a := initialPrefix L M s t p
  have hz : a ≫ r ≫ f = a ≫ r ≫ g := by
    change initialPrefix L M s t p ≫ value L M ≫ f = initialPrefix L M s t p ≫ value L M ≫ g
    simp only [initialPrefix, make_value_assoc, Category.assoc, unit]
  have ht := N.iterate_invariant (advance L M (A)) (r ≫ f) (r ≫ g) step a ((p ≫ word L M s t) ≫ L.length N) hz
  change prefixStage L M N s t p _ ≫ r ≫ f = prefixStage L M N s t p _ ≫ r ≫ g at ht
  rw [← Category.assoc, ← Category.assoc] at ht
  change prefixAt L M N s t p _ ≫ f = prefixAt L M N s t p _ ≫ g at ht
  rw [prefixAt_length, Category.id_comp, Category.id_comp] at ht
  exact ht

end InternalGraphPaths
end CategoricalEssentialIncompleteness.V46
