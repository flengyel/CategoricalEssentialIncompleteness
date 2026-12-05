module

public import CategoricalEssentialIncompleteness.V46NonemptyLists

/-! # Nonempty graph paths in Maietti's description of the free internal category

The two maps on nonempty edge words delete the last target and the
first source. Their equalizer determines both endpoints of a path.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.InternalGraphPaths
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {E V U : D} (L : StableListAlgebra E) (M : StableListAlgebra V) (s t : E ⟶ V)
local notation "W" => E ⨯ L.algebra.carrier

def targetParts : W ⟶ M.algebra.carrier ⨯ V := M.splitLast (prod.fst ≫ t) (prod.snd ≫ L.mapEntries M t)
def targetsWithoutLast : W ⟶ M.algebra.carrier := targetParts L M t ≫ prod.fst
def sourcesWithoutFirst : W ⟶ M.algebra.carrier := prod.snd ≫ L.mapEntries M s
def lastTarget : W ⟶ V := targetParts L M t ≫ prod.snd

theorem targetParts_word (i : U ⟶ W) :
    M.concat (i ≫ targetsWithoutLast L M t) ((i ≫ lastTarget L M t) ≫ M.singleton) =
      M.consEntry ((i ≫ prod.fst) ≫ t) ((i ≫ prod.snd) ≫ L.mapEntries M t) := by
  have h := congrArg (i ≫ ·) (M.splitLast_snoc (prod.fst ≫ t) (prod.snd ≫ L.mapEntries M t))
  change i ≫ targetParts L M t ≫ M.snoc = _ at h
  change M.concat (i ≫ targetParts L M t ≫ prod.fst) ((i ≫ targetParts L M t ≫ prod.snd) ≫ M.singleton) = _
  rw [← Category.assoc, StableListAlgebra.snoc, M.comp_concat, M.comp_consEntry] at h
  simpa only [Category.assoc] using h

def nonemptyPaths := equalizer (targetsWithoutLast L M t) (sourcesWithoutFirst L M s)
def nonemptyWord : nonemptyPaths L M s t ⟶ W := equalizer.ι _ _

def nonemptyPath : nonemptyPaths L M s t ⟶ paths L M s t := by
  let i := nonemptyWord L M s t
  refine lift L M s t ((i ≫ prod.fst) ≫ s) (i ≫ lastTarget L M t) (L.consEntry (i ≫ prod.fst) (i ≫ prod.snd)) ?_
  change M.concat (_ ≫ L.mapEntries M s) _ = M.consEntry _ (_ ≫ L.mapEntries M t)
  rw [L.cons_mapEntries, L.cons_mapEntries, M.cons_concat]
  apply congrArg (M.consEntry _)
  have he : i ≫ targetsWithoutLast L M t = (i ≫ prod.snd) ≫ L.mapEntries M s :=
    (equalizer.condition _ _).trans (Category.assoc _ _ _).symm
  rw [← he]
  exact targetParts_word L M t i

@[reassoc] theorem nonempty_source :
    nonemptyPath L M s t ≫ source L M s t = nonemptyWord L M s t ≫ prod.fst ≫ s := by
  simp [nonemptyPath, source, lift_endpoints_assoc]
@[reassoc] theorem nonempty_target :
    nonemptyPath L M s t ≫ target L M s t = nonemptyWord L M s t ≫ lastTarget L M t := by
  simp [nonemptyPath, target, lift_endpoints_assoc]
@[reassoc] theorem nonempty_word :
    nonemptyPath L M s t ≫ word L M s t = nonemptyWord L M s t ≫ L.algebra.cons := by
  simp [nonemptyPath, StableListAlgebra.consEntry]

theorem parts_of_path (p : U ⟶ paths L M s t) (j : U ⟶ W) (hj : p ≫ word L M s t = j ≫ L.algebra.cons) :
    j ≫ targetParts L M t = prod.lift (j ≫ sourcesWithoutFirst L M s) (p ≫ target L M s t) := by
  have hw : p ≫ word L M s t = L.consEntry (j ≫ prod.fst) (j ≫ prod.snd) := by
    simpa only [StableListAlgebra.consEntry, ← prod.comp_lift_assoc, prod.lift_fst_snd, Category.id_comp] using hj
  have h := (cons_condition L M s t p _ _ hw).2
  apply M.snoc_injective
  have h₁ := congrArg (j ≫ ·) (M.splitLast_snoc (prod.fst ≫ t) (prod.snd ≫ L.mapEntries M t))
  change j ≫ targetParts L M t ≫ M.snoc = _ at h₁
  rw [Category.assoc, h₁, M.comp_consEntry, M.pair_snoc]
  simpa only [sourcesWithoutFirst, Category.assoc] using h.symm

/-- The inclusion of the nonempty-path equalizer is the pullback of cons. -/
theorem nonemptyPullback : IsPullback (nonemptyPath L M s t) (nonemptyWord L M s t) (word L M s t) L.algebra.cons := by
  refine IsPullback.mk' (nonempty_word L M s t) (fun _ _ _ _ h => (cancel_mono (equalizer.ι _ _)).mp h) ?_
  intro U p j hj
  have hp := parts_of_path L M s t p j hj
  have he : j ≫ targetsWithoutLast L M t = j ≫ sourcesWithoutFirst L M s := by
    simpa only [targetsWithoutLast, Category.assoc, prod.lift_fst] using congrArg (· ≫ prod.fst) hp
  let f := equalizer.lift j he
  have hf : f ≫ nonemptyWord L M s t = j := equalizer.lift_ι _ _
  refine ⟨f, ?_, hf⟩
  apply hom_ext L M s t
  · rw [Category.assoc, nonempty_source, ← Category.assoc, hf]
    rw [← Category.assoc]
    apply (cons_condition L M s t p (j ≫ prod.fst) (j ≫ prod.snd) ?_).1
    simpa only [StableListAlgebra.consEntry, ← prod.comp_lift_assoc, prod.lift_fst_snd, Category.id_comp] using hj
  · rw [Category.assoc, nonempty_target, ← Category.assoc, hf]
    simpa only [lastTarget, Category.assoc, prod.lift_snd] using congrArg (· ≫ prod.snd) hp
  · rw [Category.assoc, nonempty_word, ← Category.assoc, hf, hj]

/-- The inclusion of identities is the pullback of nil. -/
theorem identityPullback : IsPullback (identityPath L M s t) (terminal.from _) (word L M s t) L.algebra.nil := by
  refine IsPullback.mk' (identity_word L M s t) ?_ ?_
  · intro U a b h _
    simpa only [Category.assoc, identity_source, Category.comp_id] using congrArg (· ≫ source L M s t) h
  · intro U p z hz
    refine ⟨p ≫ source L M s t, ?_, terminalIsTerminal.hom_ext _ _⟩
    exact (eq_identity_of_empty L M s t p (hz.trans (congrArg (· ≫ L.algebra.nil) (terminalIsTerminal.hom_ext _ _)))).symm

def pathsColimit : IsColimit (BinaryCofan.mk (identityPath L M s t) (nonemptyPath L M s t)) :=
  ((BinaryCofan.isVanKampen_iff _).mp (FinitaryExtensive.vanKampen _ L.constructorsColimit)
    (BinaryCofan.mk (identityPath L M s t) (nonemptyPath L M s t))
    (terminal.from _) (nonemptyWord L M s t) (word L M s t) (identity_word L M s t).symm (nonempty_word L M s t).symm).mpr
      ⟨identityPullback L M s t, nonemptyPullback L M s t⟩ |>.some

def identityNonemptyIso : V ⨿ nonemptyPaths L M s t ≅ paths L M s t :=
  (coprodIsCoprod _ _).coconePointUniqueUpToIso (pathsColimit L M s t)

end CategoricalEssentialIncompleteness.V46.InternalGraphPaths
