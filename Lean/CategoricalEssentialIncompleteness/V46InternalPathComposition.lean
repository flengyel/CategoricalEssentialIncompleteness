module

public import CategoricalEssentialIncompleteness.V46RuleStackPaths

/-! # Concatenation of composable paths in Appendix A.1 -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46
namespace StableListAlgebra

variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {E V : D} (L : StableListAlgebra E)

/-- A list equation depending on `P` holds when its equalizer contains nil and
is closed under cons in the slice over `P`. -/
theorem hom_ext_of_nil_cons {P Y : D} (f g : P ⨯ L.algebra.carrier ⟶ Y)
    (hn : ∀ {U : D} (p : U ⟶ P),
      prod.lift p (terminal.from U ≫ L.algebra.nil) ≫ f =
        prod.lift p (terminal.from U ≫ L.algebra.nil) ≫ g)
    (hc : ∀ {U : D} (p : U ⟶ P) (e : U ⟶ E) (w : U ⟶ L.algebra.carrier),
      prod.lift p w ≫ f = prod.lift p w ≫ g →
      prod.lift p (prod.lift e w ≫ L.algebra.cons) ≫ f =
        prod.lift p (prod.lift e w ≫ L.algebra.cons) ≫ g) : f = g := by
  let K : Over P := Over.mk (equalizer.ι f g ≫ prod.fst)
  let i : K ⟶ constantFamily P L.algebra.carrier := Over.homMk (equalizer.ι f g) rfl
  let Q := constantFamily P E ⨯ K
  let t : Q.left ⟶ equalizer f g := (prod.snd : Q ⟶ K).left
  let e : Q.left ⟶ E := (prod.fst : Q ⟶ constantFamily P E).left ≫ prod.snd
  let w : Q.left ⟶ L.algebra.carrier := t ≫ equalizer.ι f g ≫ prod.snd
  have eta : prod.lift Q.hom w = t ≫ equalizer.ι f g := by
    apply prod.hom_ext
    · rw [prod.lift_fst, Category.assoc]
      change (constantFamily P E ⨯ K).hom = (prod.snd : Q ⟶ K).left ≫ K.hom
      exact (Over.w (prod.snd : Q ⟶ K)).symm
    · simp [w]
  have hrec := hc Q.hom e w (by rw [eta, Category.assoc, Category.assoc]; exact congrArg (t ≫ ·) (equalizer.condition f g))
  let B : ListAlgebra (constantFamily P E) := {
    carrier := K
    nil := Over.homMk (equalizer.lift _ (hn (⊤_ (Over P)).hom)) (by simp [K])
    cons := Over.homMk (equalizer.lift _ hrec) (by simp [K, Q]) }
  let μ : B.asAlgebra ⟶ (L.algebra.withParameters P).asAlgebra := {
    f := i
    h := by
      change coprod.map (𝟙 _) (prod.map (𝟙 _) i) ≫
        coprod.desc (L.algebra.withParameters P).nil (L.algebra.withParameters P).cons =
        coprod.desc B.nil B.cons ≫ i
      apply coprod.hom_ext
      · simp only [coprod.inl_map_assoc, Category.id_comp, coprod.inl_desc, coprod.inl_desc_assoc]
        apply Over.OverMorphism.ext
        simp [B, i, ListAlgebra.withParameters, Over.comp_left]
      · simp only [coprod.inr_map_assoc, coprod.inr_desc, coprod.inr_desc_assoc]
        apply Over.OverMorphism.ext
        apply prod.hom_ext
        · exact (Over.w (prod.map (𝟙 _) i ≫ (L.algebra.withParameters P).cons)).trans
            (Over.w (B.cons ≫ i)).symm
        · have hf := congrArg Over.Hom.left (prod.map_fst (𝟙 (constantFamily P E)) i)
          have hs := congrArg Over.Hom.left (prod.map_snd (𝟙 (constantFamily P E)) i)
          simp only [Over.comp_left, Category.comp_id] at hf hs
          change (_ ≫ prod.lift _ _ ) ≫ prod.snd = _
          simp only [Category.assoc, prod.lift_snd, prod.comp_lift_assoc]
          change prod.lift ((prod.map (𝟙 _) i).left ≫
              ((prod.fst : constantFamily P E ⨯ constantFamily P L.algebra.carrier ⟶ _).left ≫ prod.snd))
              ((prod.map (𝟙 _) i).left ≫
              ((prod.snd : constantFamily P E ⨯ constantFamily P L.algebra.carrier ⟶ _).left ≫ prod.snd)) ≫
              L.algebra.cons = (equalizer.lift _ hrec ≫ equalizer.ι f g) ≫ prod.snd
          rw [← Category.assoc, ← Category.assoc, hf, hs, equalizer.lift_ι, prod.lift_snd]
          rw [Category.assoc]
          rfl }
  have h := congrArg (fun k => k.f.left) ((L.stable P).hom_ext
    ((L.stable P).to B.asAlgebra ≫ μ) (𝟙 _))
  change ((L.stable P).to B.asAlgebra).f.left ≫ equalizer.ι f g = 𝟙 _ at h
  calc
    f = (((L.stable P).to B.asAlgebra).f.left ≫ equalizer.ι f g) ≫ f := by rw [h, Category.id_comp]
    _ = (((L.stable P).to B.asAlgebra).f.left ≫ equalizer.ι f g) ≫ g := by
      rw [Category.assoc, Category.assoc]
      exact congrArg (_ ≫ ·) (equalizer.condition f g)
    _ = g := by rw [h, Category.id_comp]

variable {U T : D}

def emptyWord (U : D) : U ⟶ L.algebra.carrier := terminal.from _ ≫ L.algebra.nil
def consEntry (a : U ⟶ E) (w : U ⟶ L.algebra.carrier) : U ⟶ L.algebra.carrier :=
  prod.lift a w ≫ L.algebra.cons

/-- Concatenation, in the order in which the paths are traversed. -/
def concat (w v : U ⟶ L.algebra.carrier) : U ⟶ L.algebra.carrier :=
  prod.lift v w ≫ L.appendParameterValue

@[simp] theorem comp_emptyWord (k : T ⟶ U) : k ≫ L.emptyWord U = L.emptyWord T := by
  simp [emptyWord]
@[simp] theorem comp_consEntry (k : T ⟶ U) (a w) :
    k ≫ L.consEntry a w = L.consEntry (k ≫ a) (k ≫ w) := by simp [consEntry, prod.comp_lift_assoc]
@[simp] theorem comp_concat (k : T ⟶ U) (w v) :
    k ≫ L.concat w v = L.concat (k ≫ w) (k ≫ v) := by simp [concat, prod.comp_lift_assoc]

@[simp] theorem empty_concat (w : U ⟶ L.algebra.carrier) :
    L.concat (L.emptyWord U) w = w := L.appendParameterValue_nil w
@[simp] theorem cons_concat (a : U ⟶ E) (w v : U ⟶ L.algebra.carrier) :
    L.concat (L.consEntry a w) v = L.consEntry a (L.concat w v) :=
  L.appendParameterValue_cons v a w

@[simp] theorem concat_empty (w : U ⟶ L.algebra.carrier) : L.concat w (L.emptyWord U) = w := by
  have h : L.concat (prod.snd : U ⨯ L.algebra.carrier ⟶ _) (L.emptyWord _) = prod.snd := by
    apply L.hom_ext_of_nil_cons
    · intro T p
      simp only [comp_concat, prod.lift_snd, comp_emptyWord]
      exact L.empty_concat _
    · intro T p e t ih
      simp only [comp_concat, prod.lift_snd, comp_emptyWord] at ih ⊢
      exact (L.cons_concat e t _).trans (congrArg (L.consEntry e) ih)
  simpa using congrArg (prod.lift (𝟙 U) w ≫ ·) h

theorem concat_assoc (u v w : U ⟶ L.algebra.carrier) :
    L.concat (L.concat u v) w = L.concat u (L.concat v w) := by
  have h : L.concat (L.concat (prod.snd : U ⨯ L.algebra.carrier ⟶ _) (prod.fst ≫ v))
        (prod.fst ≫ w) = L.concat prod.snd (prod.fst ≫ L.concat v w) := by
    apply L.hom_ext_of_nil_cons
    · intro T p
      simp only [comp_concat, prod.lift_snd, prod.lift_fst_assoc]
      change L.concat (L.concat (L.emptyWord T) _) _ = L.concat (L.emptyWord T) _
      simp
    · intro T p e t ih
      simp only [comp_concat, prod.lift_snd, prod.lift_fst_assoc] at ih ⊢
      change L.concat (L.concat (L.consEntry e t) _) _ = L.concat (L.consEntry e t) _
      simp only [cons_concat, ih]
  simpa using congrArg (prod.lift (𝟙 U) u ≫ ·) h

variable (M : StableListAlgebra V) (f : E ⟶ V)

@[simp] theorem empty_mapEntries :
    L.emptyWord U ≫ L.mapEntries M f = M.emptyWord U := by simp [emptyWord]
@[simp] theorem cons_mapEntries (a : U ⟶ E) (w : U ⟶ L.algebra.carrier) :
    L.consEntry a w ≫ L.mapEntries M f = M.consEntry (a ≫ f) (w ≫ L.mapEntries M f) := by
  simp [consEntry, mapEntries_cons, prod.lift_map_assoc, Category.assoc]

theorem concat_mapEntries (u v : U ⟶ L.algebra.carrier) :
    L.concat u v ≫ L.mapEntries M f = M.concat (u ≫ L.mapEntries M f) (v ≫ L.mapEntries M f) := by
  have h : (L.concat (prod.snd : U ⨯ L.algebra.carrier ⟶ _) (prod.fst ≫ v)) ≫ L.mapEntries M f =
      M.concat (prod.snd ≫ L.mapEntries M f) (prod.fst ≫ (v ≫ L.mapEntries M f)) := by
    apply L.hom_ext_of_nil_cons
    · intro T p
      simp only [← Category.assoc, comp_concat, prod.lift_snd, prod.lift_fst]
      change L.concat (L.emptyWord T) _ ≫ L.mapEntries M f =
        M.concat (L.emptyWord T ≫ L.mapEntries M f) _
      rw [empty_concat, empty_mapEntries, empty_concat]
    · intro T p a t ih
      simp only [← Category.assoc, comp_concat, prod.lift_snd, prod.lift_fst] at ih ⊢
      change L.concat (L.consEntry a t) _ ≫ L.mapEntries M f =
        M.concat (L.consEntry a t ≫ L.mapEntries M f) _
      rw [cons_concat, cons_mapEntries, cons_mapEntries, cons_concat, ih]
  simpa [← Category.assoc] using congrArg (prod.lift (𝟙 U) u ≫ ·) h

theorem singleton_concat (a : U ⟶ E) (w : U ⟶ L.algebra.carrier) :
    L.concat (a ≫ L.singleton) w = L.consEntry a w := by
  have e : a ≫ L.singleton = L.consEntry a (L.emptyWord U) := by
    simp [singleton, consEntry, emptyWord, prod.comp_lift_assoc]
  rw [e, cons_concat, empty_concat]

end StableListAlgebra
namespace InternalGraphPaths

variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {E V : D} (L : StableListAlgebra E) (M : StableListAlgebra V) (s t : E ⟶ V)
variable {X : D}

def source : paths L M s t ⟶ V := endpoints L M s t ≫ prod.fst
def target : paths L M s t ⟶ V := endpoints L M s t ≫ prod.snd

/-- Each path starts and ends at its assigned endpoints and successive edges match. -/
theorem composable (p : X ⟶ paths L M s t) :
    M.concat (p ≫ word L M s t ≫ L.mapEntries M s) ((p ≫ target L M s t) ≫ M.singleton) =
    M.concat ((p ≫ source L M s t) ≫ M.singleton) (p ≫ word L M s t ≫ L.mapEntries M t) := by
  rw [M.singleton_concat]
  have h := congrArg (p ≫ ·) (equalizer.condition (sources L M s) (targets L M t))
  simpa only [sources, targets, StableListAlgebra.concat, StableListAlgebra.consEntry, source,
    target, word, endpoints, prod.comp_lift_assoc, Category.assoc] using h

/-- The source, target and edge word jointly determine the path. -/
theorem hom_ext (p q : X ⟶ paths L M s t)
    (ha : p ≫ source L M s t = q ≫ source L M s t)
    (hb : p ≫ target L M s t = q ≫ target L M s t)
    (hw : p ≫ word L M s t = q ≫ word L M s t) : p = q := by
  apply (cancel_mono (equalizer.ι (sources L M s) (targets L M t))).mp
  apply prod.hom_ext
  · apply prod.hom_ext
    · simpa only [source, endpoints, Category.assoc] using ha
    · simpa only [target, endpoints, Category.assoc] using hb
  · simpa only [word, Category.assoc] using hw

/-- Concatenate a composable pair of paths over any common parameter. -/
def compose (p q : X ⟶ paths L M s t) (h : p ≫ target L M s t = q ≫ source L M s t) :
    X ⟶ paths L M s t :=
  lift L M s t (p ≫ source L M s t) (q ≫ target L M s t)
    (L.concat (p ≫ word L M s t) (q ≫ word L M s t)) (by
      change M.concat (L.concat _ _ ≫ L.mapEntries M s) _ =
        M.consEntry _ (L.concat _ _ ≫ L.mapEntries M t)
      rw [L.concat_mapEntries, L.concat_mapEntries, ← M.singleton_concat]
      have hp := composable L M s t p
      have hq := composable L M s t q
      have he := congrArg (· ≫ M.singleton) h
      simp only [Category.assoc] at hp hq he ⊢
      rw [M.concat_assoc, hq, ← he, ← M.concat_assoc, hp, M.concat_assoc])

@[simp, reassoc] theorem compose_source (p q : X ⟶ paths L M s t) (h) :
    compose L M s t p q h ≫ source L M s t = p ≫ source L M s t := by
  simp [compose, source, lift_endpoints_assoc]
@[simp, reassoc] theorem compose_target (p q : X ⟶ paths L M s t) (h) :
    compose L M s t p q h ≫ target L M s t = q ≫ target L M s t := by
  simp [compose, target, lift_endpoints_assoc]
@[simp, reassoc] theorem compose_word (p q : X ⟶ paths L M s t) (h) :
    compose L M s t p q h ≫ word L M s t = L.concat (p ≫ word L M s t) (q ≫ word L M s t) := by
  simp [compose]

@[simp, reassoc] theorem identity_source : identityPath L M s t ≫ source L M s t = 𝟙 _ := by
  simp [identityPath, source, lift_endpoints_assoc]
@[simp, reassoc] theorem identity_target : identityPath L M s t ≫ target L M s t = 𝟙 _ := by
  simp [identityPath, target, lift_endpoints_assoc]
@[simp, reassoc] theorem identity_word :
    identityPath L M s t ≫ word L M s t = L.emptyWord V := by simp [identityPath, StableListAlgebra.emptyWord]

@[simp] theorem identity_compose (p : X ⟶ paths L M s t) :
    compose L M s t ((p ≫ source L M s t) ≫ identityPath L M s t) p (by simp) = p := by
  apply hom_ext L M s t <;> simp

@[simp] theorem compose_identity (p : X ⟶ paths L M s t) :
    compose L M s t p ((p ≫ target L M s t) ≫ identityPath L M s t) (by simp) = p := by
  apply hom_ext L M s t <;> simp

theorem compose_assoc (p q r : X ⟶ paths L M s t)
    (h : p ≫ target L M s t = q ≫ source L M s t)
    (k : q ≫ target L M s t = r ≫ source L M s t) :
    compose L M s t (compose L M s t p q h) r (by simpa using k) =
    compose L M s t p (compose L M s t q r k) (by simpa using h) := by
  apply hom_ext L M s t
  · simp
  · simp
  · simp [L.concat_assoc]

/-- Composition on the pullback of the target of the first path and the source of the second. -/
def composition :
    pullback (target L M s t) (source L M s t) ⟶ paths L M s t :=
  compose L M s t (pullback.fst _ _) (pullback.snd _ _) pullback.condition

end InternalGraphPaths
end CategoricalEssentialIncompleteness.V46
