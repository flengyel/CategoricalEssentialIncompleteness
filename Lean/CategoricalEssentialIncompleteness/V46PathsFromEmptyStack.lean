module

public import CategoricalEssentialIncompleteness.V46RuleStackPrefixComposition

/-! # Composing paths from the empty stack

The product of two such paths first performs the first path, then performs
the second path with every intermediate stack prefixed by the endpoint of
the first. The identity is the empty path at the empty stack.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.RuleStackPaths
open InternalGraphPaths
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable (lists : (X : D) → StableListAlgebra X) {F : D} {N : ℕ} (R : RulePresentation F N)
variable {U : D}

abbrev fromEmpty := equalizer (pathSource lists R) ((lists F).emptyWord (path lists R))
abbrev underlyingPath : fromEmpty lists R ⟶ path lists R := equalizer.ι _ _
abbrev endpoint : fromEmpty lists R ⟶ stack (F := F) lists := underlyingPath lists R ≫ pathTarget lists R

@[simp, reassoc] theorem fromEmpty_source : underlyingPath lists R ≫ pathSource lists R = (lists F).emptyWord _ := by
  exact equalizer.condition _ _ |>.trans ((lists F).comp_emptyWord _)

def fromPath (p : U ⟶ path lists R) (h : p ≫ pathSource lists R = (lists F).emptyWord _) : U ⟶ fromEmpty lists R :=
  equalizer.lift p (h.trans ((lists F).comp_emptyWord p).symm)

@[simp, reassoc] theorem fromPath_path (p : U ⟶ path lists R) (h) : fromPath lists R p h ≫ underlyingPath lists R = p :=
  equalizer.lift_ι _ _

def emptyPath (U : D) : U ⟶ fromEmpty lists R :=
  fromPath lists R ((lists F).emptyWord U ≫ identityPath _ _ _ _) (by simp [pathSource])

@[simp, reassoc] theorem emptyPath_path : emptyPath lists R U ≫ underlyingPath lists R = (lists F).emptyWord U ≫ identityPath _ _ _ _ :=
  fromPath_path _ _ _ _

@[simp, reassoc] theorem emptyPath_endpoint : emptyPath lists R U ≫ endpoint lists R = (lists F).emptyWord U := by
  rw [endpoint, ← Category.assoc, emptyPath_path]
  simp [pathTarget]

def proofFromEmpty (u : U ⟶ (derivations lists R).left) : U ⟶ fromEmpty lists R :=
  fromPath lists R (u ≫ proofPath lists R) (by simp [proofPath_source])

@[simp, reassoc] theorem proofFromEmpty_path (u : U ⟶ (derivations lists R).left) :
    proofFromEmpty lists R u ≫ underlyingPath lists R = u ≫ proofPath lists R := fromPath_path _ _ _ _

@[simp, reassoc] theorem proofFromEmpty_endpoint (u : U ⟶ (derivations lists R).left) :
    proofFromEmpty lists R u ≫ endpoint lists R = (u ≫ (derivations lists R).hom) ≫ (lists F).singleton := by
  rw [endpoint, ← Category.assoc, proofFromEmpty_path, Category.assoc, proofPath_target, Category.assoc]

theorem prefixPath_natural {Z : D} (k : Z ⟶ U) (s : U ⟶ stack (F := F) lists) (p : U ⟶ path lists R) :
    k ≫ prefixPath lists R s p = prefixPath lists R (k ≫ s) (k ≫ p) :=
  (prefixMorphism lists R).comp_image _ _ _ _ _ _ _

theorem prefixPath_compose (s : U ⟶ stack (F := F) lists) (p q : U ⟶ path lists R)
    (h : p ≫ pathTarget lists R = q ≫ pathSource lists R) :
    prefixPath lists R s (compose _ _ _ _ p q h) =
      compose _ _ _ _ (prefixPath lists R s p) (prefixPath lists R s q) (by simp [h]) :=
  (prefixMorphism lists R).image_compose _ _ _ _ _ _ _ _

theorem prefixPath_identity (v s : U ⟶ stack (F := F) lists) :
    prefixPath lists R v (s ≫ identityPath _ _ _ _) = (lists F).concat v s ≫ identityPath _ _ _ _ := by
  apply ((prefixMorphism lists R).image_identity _ _ _ _ v s).trans
  congr 1
  simp [GraphMap.vertexAt, prefixMorphism, prefixStack]

def joinPaths (a b : U ⟶ fromEmpty lists R) : U ⟶ fromEmpty lists R := by
  let p := a ≫ underlyingPath lists R
  let q := prefixPath lists R (a ≫ endpoint lists R) (b ≫ underlyingPath lists R)
  have he : p ≫ pathTarget lists R = q ≫ pathSource lists R := by simp [p, q, endpoint, fromEmpty_source]
  exact fromPath lists R (compose _ _ _ _ p q he) (by simp [p, fromEmpty_source])

@[simp, reassoc] theorem joinPaths_path (a b : U ⟶ fromEmpty lists R) :
    joinPaths lists R a b ≫ underlyingPath lists R =
    compose _ _ _ _ (a ≫ underlyingPath lists R) (prefixPath lists R (a ≫ endpoint lists R) (b ≫ underlyingPath lists R))
      (by simp [endpoint, fromEmpty_source]) := fromPath_path lists R _
        (by simp only [compose_source, Category.assoc, fromEmpty_source, StableListAlgebra.comp_emptyWord])

@[simp, reassoc] theorem joinPaths_endpoint (a b : U ⟶ fromEmpty lists R) :
    joinPaths lists R a b ≫ endpoint lists R = (lists F).concat (a ≫ endpoint lists R) (b ≫ endpoint lists R) := by
  rw [endpoint, ← Category.assoc, joinPaths_path, compose_target, prefixPath_target, Category.assoc]

theorem comp_joinPaths {Z : D} (k : Z ⟶ U) (a b : U ⟶ fromEmpty lists R) :
    k ≫ joinPaths lists R a b = joinPaths lists R (k ≫ a) (k ≫ b) := by
  apply (cancel_mono (underlyingPath lists R)).mp
  rw [Category.assoc, joinPaths_path, joinPaths_path, precompose_compose]
  apply compose_congr
  · exact (Category.assoc _ _ _).symm
  · rw [prefixPath_natural, Category.assoc, Category.assoc]

theorem empty_joinPaths (a : U ⟶ fromEmpty lists R) : joinPaths lists R (emptyPath lists R U) a = a := by
  apply (cancel_mono (underlyingPath lists R)).mp
  rw [joinPaths_path]
  apply hom_ext _ _ (source lists R) (target lists R)
  · simp only [compose_source, emptyPath_path, Category.assoc, identity_source, Category.comp_id, fromEmpty_source, StableListAlgebra.comp_emptyWord]
  · simp only [compose_target, emptyPath_endpoint, prefixPath_empty]
  · simp only [compose_word, emptyPath_endpoint, prefixPath_empty, emptyPath_path, Category.assoc, identity_word]
    simp [StableListAlgebra.emptyWord]
    exact (lists (∐ (edge lists R))).empty_concat _

theorem joinPaths_empty (a : U ⟶ fromEmpty lists R) : joinPaths lists R a (emptyPath lists R U) = a := by
  apply (cancel_mono (underlyingPath lists R)).mp
  rw [joinPaths_path]
  apply hom_ext _ _ (source lists R) (target lists R)
  · simp
  · simp [emptyPath_path, prefixPath_identity, endpoint]
  · simp only [compose_word, emptyPath_path, prefixPath_identity, Category.assoc, identity_word]
    rw [StableListAlgebra.comp_emptyWord, StableListAlgebra.concat_empty]

/-- Concatenating two successive prefixes is the action of their concatenation. -/
theorem joinPaths_assoc (a b c : U ⟶ fromEmpty lists R) :
    joinPaths lists R (joinPaths lists R a b) c = joinPaths lists R a (joinPaths lists R b c) := by
  let p := a ≫ underlyingPath lists R
  let q := b ≫ underlyingPath lists R
  let r := c ≫ underlyingPath lists R
  let s := a ≫ endpoint lists R
  let t := b ≫ endpoint lists R
  let v := prefixPath lists R s q
  let w := prefixPath lists R ((lists F).concat s t) r
  have h₁ : p ≫ pathTarget lists R = v ≫ pathSource lists R := by simp [p, q, v, s, endpoint, fromEmpty_source]
  have h₂ : v ≫ pathTarget lists R = w ≫ pathSource lists R := by simp [v, w, r, q, t, endpoint, fromEmpty_source]
  have h₃ : q ≫ pathTarget lists R = prefixPath lists R t r ≫ pathSource lists R := by simp [q, r, t, endpoint, fromEmpty_source]
  apply (cancel_mono (underlyingPath lists R)).mp
  apply (joinPaths_path lists R _ _).trans
  apply Eq.trans _ (joinPaths_path lists R _ _).symm
  apply Eq.trans _ ((compose_assoc _ _ _ _ p v w h₁ h₂).trans _)
  · exact compose_congr _ _ (joinPaths_path lists R a b)
      (congrArg (fun z => prefixPath lists R z r) (joinPaths_endpoint lists R a b))
  · apply compose_congr _ _ rfl
    apply Eq.trans _ ((prefixPath_compose lists R s q (prefixPath lists R t r) h₃).symm.trans _)
    · exact compose_congr _ _ rfl (prefixPath_assoc lists R s t r).symm
    · exact congrArg (prefixPath lists R s) (joinPaths_path lists R b c).symm

end CategoricalEssentialIncompleteness.V46.RuleStackPaths
