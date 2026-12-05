module

public import CategoricalEssentialIncompleteness.V46PathCompositionAction
public import CategoricalEssentialIncompleteness.V46PathActionParameterEvaluation

/-! # Prefixes counted by the natural numbers object

Iteration stops advancing when the remaining edge word is empty. At its
length the prefix is the entire path, in any family of starting paths.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
namespace StableListAlgebra
variable {E X U : D} (L : StableListAlgebra E) (N : StableListAlgebra (⊤_ D))

def length : L.algebra.carrier ⟶ N.algebra.carrier := L.mapEntries N (terminal.from _)

theorem iterate_length (z : X ⟶ X) (x : U ⟶ X) (w : U ⟶ L.algebra.carrier) :
    N.iterate z x (w ≫ L.length N) = L.iterate z x w := by
  have h : N.iterate z (prod.fst : X ⨯ L.algebra.carrier ⟶ X) (prod.snd ≫ L.length N) =
      L.iterate z prod.fst prod.snd := by
    apply L.hom_ext_of_nil_cons
    · intro Z k
      simp only [comp_iterate, prod.lift_fst, prod.lift_snd_assoc, prod.lift_snd]
      change N.iterate z k (L.emptyWord Z ≫ L.mapEntries N _) = L.iterate z k (L.emptyWord Z)
      rw [empty_mapEntries, iterate_empty, iterate_empty]
    · intro Z k a w hw
      simp only [comp_iterate, prod.lift_fst, prod.lift_snd_assoc, prod.lift_snd] at hw ⊢
      change N.iterate z k (L.consEntry a w ≫ L.mapEntries N _) = L.iterate z k (L.consEntry a w)
      rw [cons_mapEntries, iterate_cons, iterate_cons]
      exact congrArg (· ≫ z) hw
  simpa only [comp_iterate, prod.lift_fst, prod.lift_snd_assoc, prod.lift_snd] using congrArg (prod.lift x w ≫ ·) h

end StableListAlgebra
namespace InternalGraphPaths
open Action
variable {E V U : D} (L : StableListAlgebra E) (M : StableListAlgebra V) (N : StableListAlgebra (⊤_ D)) (s t : E ⟶ V)
local notation "H" => paths L M s t
local notation "A" => compositionAction L M s t
local notation "T" => Run L M (s := s) (t := t) (target L M s t)

def initialPrefix (p : U ⟶ H) : U ⟶ T :=
  makeRun L M p ((p ≫ source L M s t) ≫ identityPath L M s t) (by simp)

def prefixStage (p : U ⟶ H) (k : U ⟶ N.algebra.carrier) : U ⟶ T :=
  N.iterate (advance L M (A)) (initialPrefix L M s t p) k

def prefixAt (p : U ⟶ H) (k : U ⟶ N.algebra.carrier) : U ⟶ H := prefixStage L M N s t p k ≫ value L M

theorem prefixAt_zero (p : U ⟶ H) :
    prefixAt L M N s t p (N.emptyWord U) = (p ≫ source L M s t) ≫ identityPath L M s t := by
  simp [prefixAt, prefixStage, initialPrefix]

theorem prefixStage_succ (p : U ⟶ H) (k : U ⟶ N.algebra.carrier) :
    prefixStage L M N s t p (N.consEntry (terminal.from U) k) =
      prefixStage L M N s t p k ≫ advance L M (A) := N.iterate_cons _ _ _ _

theorem prefixStage_empty (p : U ⟶ H) (k : U ⟶ N.algebra.carrier)
    (h : prefixStage L M N s t p k ≫ remainingWord L M = L.emptyWord U) :
    prefixStage L M N s t p (N.consEntry (terminal.from U) k) = prefixStage L M N s t p k :=
  (prefixStage_succ L M N s t p k).trans (advance_empty L M (A) _ h)

theorem prefixStage_cons (p : U ⟶ H) (k : U ⟶ N.algebra.carrier) (e : U ⟶ E) (w)
    (h : prefixStage L M N s t p k ≫ remainingWord L M = L.consEntry e w) :
    prefixStage L M N s t p (N.consEntry (terminal.from U) k) =
      advanceCons L M (A) (prefixStage L M N s t p k) e w h :=
  (prefixStage_succ L M N s t p k).trans (advance_cons L M (A) _ e w h)

theorem prefixAt_length (p : U ⟶ H) :
    prefixAt L M N s t p ((p ≫ word L M s t) ≫ L.length N) = p := by
  let x := initialPrefix L M s t p
  have hw : x ≫ remainingWord L M = p ≫ word L M s t := make_remaining_assoc L M _ _ _ _
  rw [prefixAt, prefixStage, L.iterate_length, ← hw]
  change finish L M (A) x ≫ value L M = p
  rw [← comp_actPath]
  change evaluate L M (A) p ((p ≫ source L M s t) ≫ identityPath L M s t) _ = p
  rw [evaluate_compositionAction, identity_compose]

end InternalGraphPaths
end CategoricalEssentialIncompleteness.V46
