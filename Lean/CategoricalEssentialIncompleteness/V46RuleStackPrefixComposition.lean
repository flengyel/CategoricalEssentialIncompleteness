module

public import CategoricalEssentialIncompleteness.V46PrefixedRuleActions

/-! # Identity and composition of prefixes on inference paths -/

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
variable {U P Y : D}

def prefixMorphism : GraphMap (stack (F := F) lists) (source lists R) (target lists R) (source lists R) (target lists R) :=
  ⟨prefixEdge lists R, prefixStack lists, prefixEdge_source lists R, prefixEdge_target lists R⟩

abbrev prefixedEdge (v : U ⟶ stack (F := F) lists) (e : U ⟶ ∐ (edge lists R)) := (prefixMorphism lists R).edgeAt v e

@[simp] theorem prefixedEdge_rule (i : Fin (N+1)) (r : U ⟶ R.instances i) (v s : U ⟶ stack (F := F) lists) :
    prefixedEdge lists R v (ruleEdge lists R i r s) = ruleEdge lists R i r ((lists F).concat v s) :=
  prefix_ruleEdge lists R i r s v

theorem parameterEdges_ext (f g : P ⨯ ∐ (edge lists R) ⟶ Y)
    (h : ∀ i, ∀ {Z : D} (p : Z ⟶ P) (r : Z ⟶ R.instances i) (s : Z ⟶ stack (F := F) lists),
      prod.lift p (ruleEdge lists R i r s) ≫ f = prod.lift p (ruleEdge lists R i r s) ≫ g) : f = g := by
  let G := constantFamilyFunctor P ⋙ Over.forget P
  let := FiniteSorts.constant_preservesFiniteCoproducts P
  have c := isColimitOfPreserves G (coproductIsCoproduct (edge lists R))
  apply c.hom_ext
  intro j
  let i := j.as
  let k : P ⨯ edge lists R i ⟶ edge lists R i := prod.snd
  have hh := h i (prod.fst : P ⨯ edge lists R i ⟶ _) (k ≫ prod.fst) (k ≫ prod.snd)
  have hp : prod.lift (prod.fst : P ⨯ edge lists R i ⟶ _) (ruleEdge lists R i (k ≫ prod.fst) (k ≫ prod.snd)) =
      prod.map (𝟙 P) (Sigma.ι (edge lists R) i) := by
    have he : prod.lift (k ≫ prod.fst) (k ≫ prod.snd) = k := by apply prod.hom_ext <;> simp
    apply prod.hom_ext <;> simp [ruleEdge, he, k]
  rw [hp] at hh
  exact hh

theorem prefixedEdge_empty (e : U ⟶ ∐ (edge lists R)) :
    prefixedEdge lists R ((lists F).emptyWord _) e = e := by
  have base : prefixedEdge lists R ((lists F).emptyWord _) (𝟙 _) = 𝟙 _ := by
    apply Sigma.hom_ext
    intro i
    let a : edge lists R i ⟶ R.instances i := prod.fst
    let v : edge lists R i ⟶ stack (F := F) lists := prod.snd
    have he : ruleEdge lists R i a v = Sigma.ι (edge lists R) i := by
      simp [ruleEdge, a, v]
      exact Category.id_comp _
    rw [GraphMap.comp_edgeAt, StableListAlgebra.comp_emptyWord, Category.comp_id, ← he]
    exact (prefixedEdge_rule lists R i a _ v).trans (congrArg (ruleEdge lists R i a) ((lists F).empty_concat v))
  have hh := congrArg (e ≫ ·) base
  simpa only [GraphMap.comp_edgeAt, StableListAlgebra.comp_emptyWord, Category.comp_id] using hh

theorem prefixedEdge_assoc (v s : U ⟶ stack (F := F) lists) (e : U ⟶ ∐ (edge lists R)) :
    prefixedEdge lists R v (prefixedEdge lists R s e) = prefixedEdge lists R ((lists F).concat v s) e := by
  let X := U ⨯ ∐ (edge lists R)
  let f : X ⟶ ∐ (edge lists R) := prefixedEdge lists R (prod.fst ≫ v) (prefixedEdge lists R (prod.fst ≫ s) prod.snd)
  let g : X ⟶ ∐ (edge lists R) := prefixedEdge lists R ((lists F).concat (prod.fst ≫ v) (prod.fst ≫ s)) prod.snd
  have he : f = g := by
    apply parameterEdges_ext lists R
    intro i Z p r t
    simp only [f, g, GraphMap.comp_edgeAt, StableListAlgebra.comp_concat, prod.lift_fst_assoc, prod.lift_snd,
      prefixedEdge_rule, StableListAlgebra.concat_assoc]
  simpa only [f, g, GraphMap.comp_edgeAt, StableListAlgebra.comp_concat, prod.lift_fst_assoc, prod.lift_snd, Category.id_comp]
    using congrArg (prod.lift (𝟙 U) e ≫ ·) he

local notation "Lₑ" => lists (∐ (edge lists R))

abbrev prefixWord (s : U ⟶ stack (F := F) lists) (w : U ⟶ (Lₑ).algebra.carrier) :=
  (Lₑ).mapAt (Lₑ) (prefixEdge lists R) s w

theorem prefixWord_empty (w : U ⟶ (Lₑ).algebra.carrier) :
    prefixWord lists R ((lists F).emptyWord _) w = w := by
  have h : prefixWord lists R ((lists F).emptyWord _) (prod.snd : (⊤_ D) ⨯ (Lₑ).algebra.carrier ⟶ _) = prod.snd := by
    apply (Lₑ).hom_ext_of_nil_cons
    · intro Z z
      simp only [StableListAlgebra.comp_mapAt, StableListAlgebra.comp_emptyWord, prod.lift_snd]
      exact (Lₑ).mapAt_empty (Lₑ) _ _
    · intro Z z e t ih
      simp only [StableListAlgebra.comp_mapAt, StableListAlgebra.comp_emptyWord, prod.lift_snd] at ih ⊢
      change (Lₑ).mapAt _ _ _ ((Lₑ).consEntry e t) = (Lₑ).consEntry e t
      rw [StableListAlgebra.mapAt_cons, ih]
      exact congrArg (fun a => (Lₑ).consEntry a t) (prefixedEdge_empty lists R e)
  simpa only [StableListAlgebra.comp_mapAt, StableListAlgebra.comp_emptyWord, prod.lift_snd]
    using congrArg (prod.lift (terminal.from U) w ≫ ·) h

theorem prefixWord_assoc (v s : U ⟶ stack (F := F) lists) (w : U ⟶ (Lₑ).algebra.carrier) :
    prefixWord lists R v (prefixWord lists R s w) = prefixWord lists R ((lists F).concat v s) w := by
  have h : prefixWord lists R (prod.fst ≫ v) (prefixWord lists R (prod.fst ≫ s) (prod.snd : U ⨯ (Lₑ).algebra.carrier ⟶ _)) =
      prefixWord lists R ((lists F).concat (prod.fst ≫ v) (prod.fst ≫ s)) prod.snd := by
    apply (Lₑ).hom_ext_of_nil_cons
    · intro Z z
      simp only [StableListAlgebra.comp_mapAt, StableListAlgebra.comp_concat, prod.lift_fst_assoc, prod.lift_snd]
      change (Lₑ).mapAt (Lₑ) _ _ ((Lₑ).mapAt (Lₑ) _ _ ((Lₑ).emptyWord Z)) = (Lₑ).mapAt (Lₑ) _ _ ((Lₑ).emptyWord Z)
      simp
    · intro Z z e t ih
      simp only [StableListAlgebra.comp_mapAt, StableListAlgebra.comp_concat, prod.lift_fst_assoc, prod.lift_snd] at ih ⊢
      change (Lₑ).mapAt (Lₑ) _ _ ((Lₑ).mapAt (Lₑ) _ _ ((Lₑ).consEntry e t)) = (Lₑ).mapAt (Lₑ) _ _ ((Lₑ).consEntry e t)
      rw [StableListAlgebra.mapAt_cons, StableListAlgebra.mapAt_cons, StableListAlgebra.mapAt_cons, ih]
      exact congrArg (fun a => (Lₑ).consEntry a _) (prefixedEdge_assoc lists R (z ≫ v) (z ≫ s) e)
  simpa only [StableListAlgebra.comp_mapAt, StableListAlgebra.comp_concat, prod.lift_fst_assoc, prod.lift_snd, Category.id_comp]
    using congrArg (prod.lift (𝟙 U) w ≫ ·) h

theorem prefixPath_empty (p : U ⟶ path lists R) : prefixPath lists R ((lists F).emptyWord _) p = p := by
  apply InternalGraphPaths.hom_ext _ _ (source lists R) (target lists R)
  · exact (prefixPath_source lists R _ _).trans ((lists F).empty_concat _)
  · exact (prefixPath_target lists R _ _).trans ((lists F).empty_concat _)
  · exact ((prefixMorphism lists R).image_word _ _ _ _ _ _).trans (prefixWord_empty lists R _)

theorem prefixPath_assoc (v s : U ⟶ stack (F := F) lists) (p : U ⟶ path lists R) :
    prefixPath lists R v (prefixPath lists R s p) = prefixPath lists R ((lists F).concat v s) p := by
  apply InternalGraphPaths.hom_ext _ _ (source lists R) (target lists R)
  · change _ ≫ pathSource lists R = _ ≫ pathSource lists R
    simp [StableListAlgebra.concat_assoc]
  · change _ ≫ pathTarget lists R = _ ≫ pathTarget lists R
    simp [StableListAlgebra.concat_assoc]
  · change (prefixMorphism lists R).image _ _ _ _ _ ((prefixMorphism lists R).image _ _ _ _ _ _) ≫ _ = _
    rw [GraphMap.image_word, GraphMap.image_word]
    apply (prefixWord_assoc lists R v s _).trans
    exact ((prefixMorphism lists R).image_word _ _ _ _ _ _).symm

end CategoricalEssentialIncompleteness.V46.RuleStackPaths
