module

public import CategoricalEssentialIncompleteness.V46ListIteration

/-! # Removing the first edge of an internal path -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46
namespace StableListAlgebra
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {A X U : D} (L : StableListAlgebra A)

/-- Pulling back the constructor coproduct decomposes any parameter carrying a word. -/
def casesOver (w : X ⟶ L.algebra.carrier) :
    IsColimit (BinaryCofan.mk (pullback.fst w L.algebra.nil) (pullback.fst w L.algebra.cons)) := by
  let h := (BinaryCofan.isVanKampen_iff _).mp
    (FinitaryExtensive.vanKampen _ L.constructorsColimit)
    (BinaryCofan.mk (pullback.fst w L.algebra.nil) (pullback.fst w L.algebra.cons))
  exact ((h (pullback.snd _ _) (pullback.snd _ _) w pullback.condition.symm pullback.condition.symm).mpr
    ⟨IsPullback.of_hasPullback _ _, IsPullback.of_hasPullback _ _⟩).some

theorem consEntry_injective {a b : U ⟶ A} {v w : U ⟶ L.algebra.carrier}
    (h : L.consEntry a v = L.consEntry b w) : a = b ∧ v = w := by
  let : Mono L.algebra.cons := FinitaryExtensive.mono_inr_of_isColimit L.constructorsColimit
  have k := (cancel_mono L.algebra.cons).mp h
  exact ⟨by simpa using congrArg (· ≫ prod.fst) k, by simpa using congrArg (· ≫ prod.snd) k⟩

theorem singleton_injective {a b : U ⟶ A} (h : a ≫ L.singleton = b ≫ L.singleton) : a = b := by
  apply (L.consEntry_injective (v := L.emptyWord U) (w := L.emptyWord U) ?_).1
  simpa [StableListAlgebra.singleton, consEntry, emptyWord, prod.comp_lift_assoc] using h

end StableListAlgebra
namespace InternalGraphPaths
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {E V U : D} (L : StableListAlgebra E) (M : StableListAlgebra V) (s t : E ⟶ V)

@[simp, reassoc] theorem edge_source : edgePath L M s t ≫ source L M s t = s := by
  simp [edgePath, source, lift_endpoints_assoc]
@[simp, reassoc] theorem edge_target : edgePath L M s t ≫ target L M s t = t := by
  simp [edgePath, target, lift_endpoints_assoc]
@[simp, reassoc] theorem edge_word : edgePath L M s t ≫ word L M s t = L.singleton := by simp [edgePath]

theorem empty_endpoints (p : U ⟶ paths L M s t) (h : p ≫ word L M s t = L.emptyWord U) :
    p ≫ source L M s t = p ≫ target L M s t := by
  have hc := composable L M s t p
  rw [← Category.assoc p, ← Category.assoc p (word L M s t), h,
    L.empty_mapEntries, L.empty_mapEntries, M.empty_concat, M.concat_empty] at hc
  exact M.singleton_injective hc.symm

theorem eq_identity_of_empty (p : U ⟶ paths L M s t) (h : p ≫ word L M s t = L.emptyWord U) :
    p = (p ≫ source L M s t) ≫ identityPath L M s t := by
  apply hom_ext L M s t
  · simp
  · simp only [Category.assoc, identity_target, Category.comp_id]
    exact (empty_endpoints L M s t p h).symm
  · simpa only [Category.assoc, identity_word, StableListAlgebra.comp_emptyWord] using h

theorem cons_condition (p : U ⟶ paths L M s t) (e : U ⟶ E) (w)
    (h : p ≫ word L M s t = L.consEntry e w) :
    e ≫ s = p ≫ source L M s t ∧
    M.concat (w ≫ L.mapEntries M s) ((p ≫ target L M s t) ≫ M.singleton) =
      M.consEntry (e ≫ t) (w ≫ L.mapEntries M t) := by
  apply M.consEntry_injective
  have hc := composable L M s t p
  rw [← Category.assoc p (word L M s t), ← Category.assoc p (word L M s t), h,
    L.cons_mapEntries, L.cons_mapEntries, M.cons_concat, M.singleton_concat] at hc
  exact hc

/-- The remaining path begins at the target of its first edge. -/
def remainder (p : U ⟶ paths L M s t) (e : U ⟶ E) (w)
    (h : p ≫ word L M s t = L.consEntry e w) : U ⟶ paths L M s t :=
  lift L M s t (e ≫ t) (p ≫ target L M s t) w (cons_condition L M s t p e w h).2

@[simp] theorem remainder_source (p : U ⟶ paths L M s t) (e w h) :
    remainder L M s t p e w h ≫ source L M s t = e ≫ t := by simp [remainder, source, lift_endpoints_assoc]
@[simp] theorem remainder_target (p : U ⟶ paths L M s t) (e w h) :
    remainder L M s t p e w h ≫ target L M s t = p ≫ target L M s t := by simp [remainder, target, lift_endpoints_assoc]
@[simp] theorem remainder_word (p : U ⟶ paths L M s t) (e w h) :
    remainder L M s t p e w h ≫ word L M s t = w := by simp [remainder]

/-- A nonempty path is the composite of its first edge and its remainder. -/
theorem edge_remainder (p : U ⟶ paths L M s t) (e : U ⟶ E) (w)
    (h : p ≫ word L M s t = L.consEntry e w) :
    compose L M s t (e ≫ edgePath L M s t) (remainder L M s t p e w h) (by simp) = p := by
  apply hom_ext L M s t
  · simpa only [compose_source, Category.assoc, edge_source] using (cons_condition L M s t p e w h).1
  · simp
  · simp only [compose_word, Category.assoc, edge_word, remainder_word, L.singleton_concat, h]

end InternalGraphPaths
end CategoricalEssentialIncompleteness.V46
