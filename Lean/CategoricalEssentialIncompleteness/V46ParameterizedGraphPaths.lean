module

public import CategoricalEssentialIncompleteness.V46InternalPathComposition

/-! # Maps of internal paths depending on a parameter

A morphism of graphs over a fixed parameter acts on the edge word and on
its two endpoints. The source and target equations give the path condition.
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
variable {A B C P U : D} (L : StableListAlgebra A) (M : StableListAlgebra B)

def mapWithParameter (f : P ⨯ A ⟶ B) : P ⨯ L.algebra.carrier ⟶ M.algebra.carrier :=
  L.parameterFold (terminal.from P ≫ M.algebra.nil)
    (M.consEntry (prod.lift prod.fst (prod.snd ≫ prod.fst) ≫ f) (prod.snd ≫ prod.snd))

def mapAt (f : P ⨯ A ⟶ B) (p : U ⟶ P) (w : U ⟶ L.algebra.carrier) :
    U ⟶ M.algebra.carrier := prod.lift p w ≫ L.mapWithParameter M f

@[simp] theorem comp_mapAt {T : D} (g : T ⟶ U) (f : P ⨯ A ⟶ B) (p w) :
    g ≫ L.mapAt M f p w = L.mapAt M f (g ≫ p) (g ≫ w) := by simp [mapAt, prod.comp_lift_assoc]

@[simp] theorem mapAt_empty (f : P ⨯ A ⟶ B) (p : U ⟶ P) :
    L.mapAt M f p (L.emptyWord U) = M.emptyWord U := by
  have h := congrArg (p ≫ ·) (L.parameterFold_nil (terminal.from P ≫ M.algebra.nil)
    (M.consEntry (prod.lift prod.fst (prod.snd ≫ prod.fst) ≫ f) (prod.snd ≫ prod.snd)))
  simpa [parameterNil, mapAt, mapWithParameter, emptyWord, prod.comp_lift_assoc, Category.assoc] using h

@[simp] theorem mapAt_cons (f : P ⨯ A ⟶ B) (p : U ⟶ P) (a : U ⟶ A) (w) :
    L.mapAt M f p (L.consEntry a w) = M.consEntry (prod.lift p a ≫ f) (L.mapAt M f p w) := by
  have h := congrArg (prod.lift p (prod.lift a w) ≫ ·)
    (L.parameterFold_cons (terminal.from P ≫ M.algebra.nil)
      (M.consEntry (prod.lift prod.fst (prod.snd ≫ prod.fst) ≫ f) (prod.snd ≫ prod.snd)))
  simpa [parameterCons, parameterRec, mapAt, mapWithParameter, consEntry, prod.comp_lift_assoc,
    prod.lift_map_assoc, Category.assoc] using h

@[simp] theorem mapAt_singleton (f : P ⨯ A ⟶ B) (p : U ⟶ P) (a : U ⟶ A) :
    L.mapAt M f p (a ≫ L.singleton) = (prod.lift p a ≫ f) ≫ M.singleton := by
  have hs {Z : D} (Q : StableListAlgebra Z) (z : U ⟶ Z) :
      z ≫ Q.singleton = Q.consEntry z (Q.emptyWord _) := by
    simp [singleton, consEntry, emptyWord, prod.comp_lift_assoc]
  rw [hs, mapAt_cons, mapAt_empty, hs]

theorem mapAt_concat (f : P ⨯ A ⟶ B) (p : U ⟶ P) (w v : U ⟶ L.algebra.carrier) :
    L.mapAt M f p (L.concat w v) = M.concat (L.mapAt M f p w) (L.mapAt M f p v) := by
  have h : L.mapAt M f (prod.fst ≫ p) (L.concat (prod.snd : U ⨯ L.algebra.carrier ⟶ _) (prod.fst ≫ v)) =
      M.concat (L.mapAt M f (prod.fst ≫ p) prod.snd) (prod.fst ≫ L.mapAt M f p v) := by
    apply L.hom_ext_of_nil_cons
    · intro T q
      simp only [comp_mapAt, comp_concat, prod.lift_fst_assoc, prod.lift_snd]
      change L.mapAt M f _ (L.concat (L.emptyWord T) _) = M.concat (L.mapAt M f _ (L.emptyWord T)) _
      simp
    · intro T q a w ih
      simp only [comp_mapAt, comp_concat, prod.lift_fst_assoc, prod.lift_snd] at ih ⊢
      change L.mapAt M f _ (L.concat (L.consEntry a w) _) = M.concat (L.mapAt M f _ (L.consEntry a w)) _
      rw [cons_concat, mapAt_cons, mapAt_cons, cons_concat, ih]
  simpa using congrArg (prod.lift (𝟙 U) w ≫ ·) h

theorem mapAt_entries (K : StableListAlgebra C) (f : P ⨯ A ⟶ B) (g : B ⟶ C)
    (p : U ⟶ P) (w : U ⟶ L.algebra.carrier) :
    L.mapAt M f p w ≫ M.mapEntries K g = L.mapAt K (f ≫ g) p w := by
  have h : L.mapAt M f (prod.fst : P ⨯ L.algebra.carrier ⟶ _) prod.snd ≫ M.mapEntries K g =
      L.mapAt K (f ≫ g) prod.fst prod.snd := by
    apply L.hom_ext_of_nil_cons
    · intro T q
      simp only [← Category.assoc, comp_mapAt, prod.lift_fst, prod.lift_snd]
      change L.mapAt M f q (L.emptyWord T) ≫ M.mapEntries K g = L.mapAt K _ q (L.emptyWord T)
      simp
    · intro T q a t ih
      simp only [← Category.assoc, comp_mapAt, prod.lift_fst, prod.lift_snd] at ih ⊢
      change L.mapAt M f q (L.consEntry a t) ≫ M.mapEntries K g = L.mapAt K _ q (L.consEntry a t)
      rw [mapAt_cons, cons_mapEntries, mapAt_cons, ih, Category.assoc]
  simpa [← Category.assoc] using congrArg (prod.lift p w ≫ ·) h

theorem entries_mapAt (K : StableListAlgebra C) (f : A ⟶ B) (g : P ⨯ B ⟶ C)
    (p : U ⟶ P) (w : U ⟶ L.algebra.carrier) :
    M.mapAt K g p (w ≫ L.mapEntries M f) = L.mapAt K (prod.map (𝟙 P) f ≫ g) p w := by
  have h : M.mapAt K g (prod.fst : P ⨯ L.algebra.carrier ⟶ _) (prod.snd ≫ L.mapEntries M f) =
      L.mapAt K (prod.map (𝟙 P) f ≫ g) prod.fst prod.snd := by
    apply L.hom_ext_of_nil_cons
    · intro T q
      simp only [comp_mapAt, prod.lift_fst, prod.lift_snd, prod.lift_snd_assoc]
      change M.mapAt K g q (L.emptyWord T ≫ L.mapEntries M f) = L.mapAt K _ q (L.emptyWord T)
      simp
    · intro T q a t ih
      simp only [comp_mapAt, prod.lift_fst, prod.lift_snd, prod.lift_snd_assoc] at ih ⊢
      change M.mapAt K g q (L.consEntry a t ≫ L.mapEntries M f) = L.mapAt K _ q (L.consEntry a t)
      rw [cons_mapEntries, mapAt_cons, mapAt_cons, ih]
      simp [prod.lift_map_assoc]
  simpa using congrArg (prod.lift p w ≫ ·) h

end StableListAlgebra
namespace InternalGraphPaths

variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {E V E' V' P U : D} (L : StableListAlgebra E) (M : StableListAlgebra V)
variable (L' : StableListAlgebra E') (M' : StableListAlgebra V')
variable {s t : E ⟶ V} {s' t' : E' ⟶ V'}

/-- Apply a parameter-dependent graph morphism to all edges of a path. -/
def mapAt (f : P ⨯ E ⟶ E') (g : P ⨯ V ⟶ V')
    (hs : f ≫ s' = prod.map (𝟙 P) s ≫ g) (ht : f ≫ t' = prod.map (𝟙 P) t ≫ g)
    (x : U ⟶ P) (q : U ⟶ paths L M s t) : U ⟶ paths L' M' s' t' :=
  lift L' M' s' t' (prod.lift x (q ≫ source L M s t) ≫ g)
    (prod.lift x (q ≫ target L M s t) ≫ g) (L.mapAt L' f x (q ≫ word L M s t)) (by
      change M'.concat (L.mapAt L' f _ _ ≫ L'.mapEntries M' s') _ =
        M'.consEntry _ (L.mapAt L' f _ _ ≫ L'.mapEntries M' t')
      rw [← M'.singleton_concat, L.mapAt_entries, L.mapAt_entries, hs, ht,
        ← L.entries_mapAt M M', ← L.entries_mapAt M M', ← M.mapAt_singleton M',
        ← M.mapAt_singleton M', ← M.mapAt_concat, ← M.mapAt_concat]
      exact congrArg (M.mapAt M' g x) (by simpa only [Category.assoc] using composable L M s t q))

end InternalGraphPaths
end CategoricalEssentialIncompleteness.V46
