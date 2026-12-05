module

public import CategoricalEssentialIncompleteness.V46ParameterizedGraphPaths
public import CategoricalEssentialIncompleteness.V46FiniteSortPolynomials

/-! # Prefixing paths in the graph of inference steps

Prefixing every intermediate stack by the same word gives a morphism of
graphs with that word as parameter. The induced morphism on paths applies
it to each edge.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.RuleStackPaths

variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable (lists : (X : D) → StableListAlgebra X) {F : D} {N : ℕ} (R : RulePresentation F N)

def prefixStack : stack (F := F) lists ⨯ stack (F := F) lists ⟶ stack (F := F) lists :=
  (lists F).concat prod.fst prod.snd

def prefixStep (i : Fin (N+1)) : stack (F := F) lists ⨯ edge lists R i ⟶ edge lists R i :=
  prod.lift (prod.snd ≫ prod.fst) ((lists F).concat prod.fst (prod.snd ≫ prod.snd))

abbrev stackProduct := constantFamilyFunctor (stack (F := F) lists) ⋙ Over.forget _

def prefixEdge : stack (F := F) lists ⨯ ∐ (edge lists R) ⟶ ∐ (edge lists R) := by
  letI := FiniteSorts.constant_preservesFiniteCoproducts (stack (F := F) lists)
  let G := stackProduct (F := F) lists
  exact inv (sigmaComparison G (edge lists R)) ≫
    Sigma.desc (fun i => prefixStep lists R i ≫ Sigma.ι (edge lists R) i)

@[reassoc] theorem prefixEdge_injection (i : Fin (N+1)) :
    prod.map (𝟙 (stack (F := F) lists)) (Sigma.ι (edge lists R) i) ≫ prefixEdge lists R =
    prefixStep lists R i ≫ Sigma.ι (edge lists R) i := by
  let := FiniteSorts.constant_preservesFiniteCoproducts (stack (F := F) lists)
  let G := stackProduct (F := F) lists
  change G.map (Sigma.ι _ i) ≫ inv (sigmaComparison G _) ≫ Sigma.desc _ = _
  rw [map_ι_comp_inv_sigmaComparison_assoc, Sigma.ι_comp_desc]

private theorem prefix_hom_ext {Y : D} (f g : stack (F := F) lists ⨯ ∐ (edge lists R) ⟶ Y)
    (h : ∀ i, prod.map (𝟙 _) (Sigma.ι (edge lists R) i) ≫ f =
      prod.map (𝟙 _) (Sigma.ι (edge lists R) i) ≫ g) : f = g := by
  let := FiniteSorts.constant_preservesFiniteCoproducts (stack (F := F) lists)
  let G := stackProduct (F := F) lists
  apply (cancel_epi (sigmaComparison G (edge lists R))).mp
  apply Sigma.hom_ext
  intro i
  simp only [ι_comp_sigmaComparison_assoc]
  exact h i

@[simp, reassoc] theorem source_injection (i : Fin (N+1)) :
    Sigma.ι (edge lists R) i ≫ source lists R =
      (lists F).concat prod.snd (prod.fst ≫ R.premises i ≫ premisesWord lists F i) :=
  Sigma.ι_comp_desc _ _

theorem prefixEdge_source :
    prefixEdge lists R ≫ source lists R =
      prod.map (𝟙 _) (source lists R) ≫ prefixStack (F := F) lists := by
  apply prefix_hom_ext lists R
  intro i
  rw [prefixEdge_injection_assoc, source_injection]
  simp [prefixStep, prefixStack, (lists F).concat_assoc]

@[simp, reassoc] theorem target_injection (i : Fin (N+1)) :
    Sigma.ι (edge lists R) i ≫ target lists R =
      (lists F).concat prod.snd (prod.fst ≫ R.conclusion i ≫ (lists F).singleton) :=
  Sigma.ι_comp_desc _ _

theorem prefixEdge_target :
    prefixEdge lists R ≫ target lists R =
      prod.map (𝟙 _) (target lists R) ≫ prefixStack (F := F) lists := by
  apply prefix_hom_ext lists R
  intro i
  rw [prefixEdge_injection_assoc, target_injection]
  simp [prefixStep, prefixStack, (lists F).concat_assoc]

abbrev path := InternalGraphPaths.paths (lists (∐ (edge lists R))) (lists (stack (F := F) lists))
  (source lists R) (target lists R)

abbrev pathSource := InternalGraphPaths.source (lists (∐ (edge lists R))) (lists (stack (F := F) lists))
  (source lists R) (target lists R)
abbrev pathTarget := InternalGraphPaths.target (lists (∐ (edge lists R))) (lists (stack (F := F) lists))
  (source lists R) (target lists R)

/-- Prefix every intermediate stack of a path by the given stack. -/
def prefixPath {U : D} (s : U ⟶ stack (F := F) lists) (q : U ⟶ path lists R) : U ⟶ path lists R :=
  InternalGraphPaths.mapAt _ _ _ _ (prefixEdge lists R) (prefixStack lists)
    (prefixEdge_source lists R) (prefixEdge_target lists R) s q

@[simp, reassoc] theorem prefixPath_source {U : D} (s : U ⟶ stack (F := F) lists) (q : U ⟶ path lists R) :
    prefixPath lists R s q ≫ pathSource lists R = (lists F).concat s (q ≫ pathSource lists R) := by
  simp [prefixPath, InternalGraphPaths.mapAt, pathSource, InternalGraphPaths.source,
    InternalGraphPaths.lift_endpoints_assoc, prefixStack]

@[simp, reassoc] theorem prefixPath_target {U : D} (s : U ⟶ stack (F := F) lists) (q : U ⟶ path lists R) :
    prefixPath lists R s q ≫ pathTarget lists R = (lists F).concat s (q ≫ pathTarget lists R) := by
  simp [prefixPath, InternalGraphPaths.mapAt, pathTarget, InternalGraphPaths.target,
    InternalGraphPaths.lift_endpoints_assoc, prefixStack]

end CategoricalEssentialIncompleteness.V46.RuleStackPaths
