module

public import CategoricalEssentialIncompleteness.V46ComposedPathActions

/-! # The unique extension of a graph action to its free category -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.InternalGraphPaths.Action
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {E V I U : D} {s t : E ⟶ V} {ρ : I ⟶ V}
variable (L : StableListAlgebra E) (M : StableListAlgebra V) (A : Action s t ρ)
local notation "T" => Run L M (s := s) (t := t) ρ
local notation "S" => source L M s t
local notation "B" => target L M s t

def actBy (k : T ⟶ I) (p : U ⟶ paths L M s t) (i : U ⟶ I) (h : p ≫ (S) = i ≫ ρ) : U ⟶ I :=
  makeRun L M p i h ≫ k

theorem act_congr (k : T ⟶ I) {p p' : U ⟶ paths L M s t} {i i' : U ⟶ I} (hp : p = p') (hi : i = i') {h h'} :
    actBy L M k p i h = actBy L M k p' i' h' := by subst p'; subst i'; rfl

theorem act_run (k : T ⟶ I) (a : U ⟶ T) :
    a ≫ k = actBy L M k (a ≫ remaining L M) (a ≫ value L M) (by simp [remaining_source]) := by
  apply congrArg (· ≫ k)
  apply pullback.hom_ext <;> simp [makeRun, remaining, value]

structure Extends (k : T ⟶ I) : Prop where
  over : k ≫ ρ = remaining L M ≫ (B)
  identity : ∀ {U : D} (v : U ⟶ V) (i : U ⟶ I) (h), actBy L M k (v ≫ identityPath L M s t) i h = i
  edge : ∀ {U : D} (e : U ⟶ E) (i : U ⟶ I) (h : e ≫ s = i ≫ ρ),
    actBy L M k (e ≫ edgePath L M s t) i (by simpa using h) = A.applyEdge e i h
  composition : ∀ {U : D} (p q : U ⟶ paths L M s t) (i : U ⟶ I)
    (hp : p ≫ (S) = i ≫ ρ) (hq : p ≫ (B) = q ≫ (S)),
    actBy L M k (compose L M s t p q hq) i (by simpa using hp) =
      actBy L M k q (actBy L M k p i hp) (by rw [actBy, Category.assoc, over, make_remaining_assoc]; exact hq.symm)

theorem evaluate_single_edge (e : U ⟶ E) (i : U ⟶ I) (h : e ≫ s = i ≫ ρ) :
    evaluate L M A (e ≫ edgePath L M s t) i (by simpa using h) = A.applyEdge e i h := by
  have hw : (e ≫ edgePath L M s t) ≫ word L M s t = L.consEntry e (L.emptyWord U) := by
    simp [StableListAlgebra.consEntry, StableListAlgebra.emptyWord, StableListAlgebra.singleton, prod.comp_lift_assoc]
  rw [evaluate_cons L M A _ _ _ e _ hw, evaluate_empty _ _ _ _ _ _ (remainder_word L M s t _ _ _ hw)]

theorem acts_on_paths : Extends L M A (actPath L M A) where
  over := actPath_over L M A
  identity := evaluate_identity L M A
  edge := evaluate_single_edge L M A
  composition := evaluate_compose L M A

theorem unique_action (k : T ⟶ I) (h : Extends L M A k) : k = actPath L M A := by
  apply actPath_unique L M A k
  · intro Z a hw
    let p := a ≫ remaining L M
    let i := a ≫ value L M
    have hp : p ≫ word L M s t = L.emptyWord Z := (Category.assoc ..).trans hw
    have hio : ((p ≫ (S)) ≫ identityPath L M s t) ≫ (S) = i ≫ ρ := by simp [p, i, remaining_source]
    exact (act_run L M k a).trans ((act_congr L M k (eq_identity_of_empty L M s t p hp) (rfl : i = i)).trans (h.identity _ i hio))
  · intro Z a e w hw
    let p := a ≫ remaining L M
    let i := a ≫ value L M
    have hp : p ≫ word L M s t = L.consEntry e w := (Category.assoc ..).trans hw
    let q := remainder L M s t p e w hp
    have hi : p ≫ (S) = i ≫ ρ := by simp [p, i, remaining_source]
    have he : e ≫ s = i ≫ ρ := (cons_condition L M s t p e w hp).1.trans hi
    have hs : (e ≫ edgePath L M s t) ≫ (S) = i ≫ ρ := by simpa using he
    have hq : (e ≫ edgePath L M s t) ≫ (B) = q ≫ (S) := by simp [q]
    exact (act_run L M k a).trans ((act_congr L M k (edge_remainder L M s t p e w hp).symm (rfl : i = i)).trans
      ((h.composition _ q i hs hq).trans (act_congr L M k rfl (h.edge e i he))))

theorem existsUniqueAction : ∃! k, Extends L M A k :=
  ⟨actPath L M A, acts_on_paths L M A, unique_action L M A⟩

end CategoricalEssentialIncompleteness.V46.InternalGraphPaths.Action
