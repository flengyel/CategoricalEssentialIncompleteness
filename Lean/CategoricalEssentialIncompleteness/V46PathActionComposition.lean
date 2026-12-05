module

public import CategoricalEssentialIncompleteness.V46PathActionLaws

/-! # Identity and composition for an action on paths -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.InternalGraphPaths.Action
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {E V I U : D} (L : StableListAlgebra E) (M : StableListAlgebra V) {s t : E ⟶ V} {ρ : I ⟶ V}
variable (A : Action s t ρ)

/-- The value produced by a path on an input with the same source. -/
def evaluate (p : U ⟶ paths L M s t) (i : U ⟶ I) (h : p ≫ source L M s t = i ≫ ρ) : U ⟶ I :=
  makeRun L M p i h ≫ actPath L M A

@[simp, reassoc] theorem evaluate_over (p : U ⟶ paths L M s t) (i : U ⟶ I) (h) :
    evaluate L M A p i h ≫ ρ = p ≫ target L M s t := by
  rw [evaluate, Category.assoc, actPath_over, make_remaining_assoc]

theorem comp_evaluate {Z : D} (k : Z ⟶ U) (p : U ⟶ paths L M s t) (i : U ⟶ I)
    (h : p ≫ source L M s t = i ≫ ρ) :
    k ≫ evaluate L M A p i h = evaluate L M A (k ≫ p) (k ≫ i) (by simp [h]) := by
  rw [evaluate, ← Category.assoc, evaluate]
  congr 1
  apply pullback.hom_ext <;> simp [makeRun]

theorem evaluate_empty (p : U ⟶ paths L M s t) (i : U ⟶ I) (h : p ≫ source L M s t = i ≫ ρ)
    (hw : p ≫ word L M s t = L.emptyWord U) : evaluate L M A p i h = i := by
  apply (actPath_empty L M A (makeRun L M p i h) (by simp [remainingWord, make_remaining_assoc, hw])).trans
  exact make_value L M p i h

@[simp] theorem evaluate_identity (v : U ⟶ V) (i : U ⟶ I)
    (h : (v ≫ identityPath L M s t) ≫ source L M s t = i ≫ ρ) :
    evaluate L M A (v ≫ identityPath L M s t) i h = i :=
  evaluate_empty L M A _ _ _ (by simp)

theorem evaluate_cons (p : U ⟶ paths L M s t) (i : U ⟶ I) (h : p ≫ source L M s t = i ≫ ρ)
    (e : U ⟶ E) (w) (hw : p ≫ word L M s t = L.consEntry e w) :
    evaluate L M A p i h = evaluate L M A (remainder L M s t p e w hw)
      (A.applyEdge e i ((cons_condition L M s t p e w hw).1.trans h)) (by simp) := by
  let a := makeRun L M p i h
  have ha : a ≫ remainingWord L M = L.consEntry e w := by simp [a, remainingWord, make_remaining_assoc, hw]
  apply (actPath_cons L M A a e w ha).trans
  unfold evaluate
  congr 1
  apply pullback.hom_ext
  · change advanceCons L M A a e w ha ≫ remaining L M = makeRun L M _ _ _ ≫ remaining L M
    simp only [advanceCons, make_remaining]
    apply hom_ext L M s t <;> simp [a]
  · change advanceCons L M A a e w ha ≫ value L M = makeRun L M _ _ _ ≫ value L M
    simp [advanceCons, a]

theorem evaluate_edge_first (q : U ⟶ paths L M s t) (e : U ⟶ E) (i : U ⟶ I)
    (he : e ≫ s = i ≫ ρ) (hq : e ≫ t = q ≫ source L M s t) :
    evaluate L M A (compose L M s t (e ≫ edgePath L M s t) q (by simpa using hq)) i
      (by simpa using he) =
      evaluate L M A q (A.applyEdge e i he) (by simp [← hq]) := by
  let p := compose L M s t (e ≫ edgePath L M s t) q (by simpa using hq)
  have hw : p ≫ word L M s t = L.consEntry e (q ≫ word L M s t) := by simp [p, L.singleton_concat]
  have hr : remainder L M s t p e (q ≫ word L M s t) hw = q := by
    apply hom_ext L M s t
    · simpa using hq
    · simp [p]
    · simp
  apply (evaluate_cons L M A p i (by simpa [p] using he) e _ hw).trans
  congr 1

end CategoricalEssentialIncompleteness.V46.InternalGraphPaths.Action
