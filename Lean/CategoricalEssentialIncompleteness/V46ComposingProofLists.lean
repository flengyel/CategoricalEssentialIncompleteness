module

public import CategoricalEssentialIncompleteness.V46PathsFromEmptyStack

/-! # The path obtained from an ordered list of proofs

Reverse the input and fold it into the paths beginning at the empty stack.
Adjoining a final proof takes the product with its path, so all preceding
conclusions are retained as its prefix.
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
variable {U Z : D}
local notation "T" => derivations lists R
local notation "L" => lists (Over.left (derivations lists R))

@[simp] theorem comp_emptyPath (k : Z ⟶ U) : k ≫ emptyPath lists R U = emptyPath lists R Z := by
  apply (cancel_mono (underlyingPath lists R)).mp
  simp only [Category.assoc, emptyPath_path, ← Category.assoc k, StableListAlgebra.comp_emptyWord]

@[simp] theorem comp_proofFromEmpty (k : Z ⟶ U) (x : U ⟶ (T).left) :
    k ≫ proofFromEmpty lists R x = proofFromEmpty lists R (k ≫ x) := by
  apply (cancel_mono (underlyingPath lists R)).mp
  simp only [Category.assoc, proofFromEmpty_path]

def pathListAlgebra : ListAlgebra (T).left where
  carrier := fromEmpty lists R
  nil := emptyPath lists R _
  cons := joinPaths lists R prod.snd (proofFromEmpty lists R prod.fst)

def foldProofs : (L).algebra.carrier ⟶ fromEmpty lists R :=
  (L).algebra.fold (L).initial (pathListAlgebra lists R)

theorem foldProofs_nil : (L).emptyWord U ≫ foldProofs lists R = emptyPath lists R U := by
  change (terminal.from U ≫ (L).algebra.nil) ≫ _ = _
  rw [Category.assoc]
  apply (congrArg (terminal.from U ≫ ·) ((L).algebra.fold_nil (L).initial (pathListAlgebra lists R))).trans
  exact comp_emptyPath lists R _

theorem foldProofs_cons (u : U ⟶ (T).left) (w : U ⟶ (L).algebra.carrier) :
    (L).consEntry u w ≫ foldProofs lists R = joinPaths lists R (w ≫ foldProofs lists R) (proofFromEmpty lists R u) := by
  change (prod.lift u w ≫ (L).algebra.cons) ≫ _ = _
  rw [Category.assoc]
  apply (congrArg (prod.lift u w ≫ ·) ((L).algebra.fold_cons (L).initial (pathListAlgebra lists R))).trans
  change prod.lift u w ≫ prod.map (𝟙 _) (foldProofs lists R) ≫ joinPaths lists R prod.snd (proofFromEmpty lists R prod.fst) = _
  rw [← Category.assoc, comp_joinPaths]
  simp [comp_proofFromEmpty]

/-- The morphism called (E) in Appendix A.1. -/
def composeProofs : (L).algebra.carrier ⟶ fromEmpty lists R := (L).reverse ≫ foldProofs lists R

@[simp] theorem composeProofs_nil : (L).emptyWord U ≫ composeProofs lists R = emptyPath lists R U := by
  rw [composeProofs, ← Category.assoc, StableListAlgebra.empty_reverse, foldProofs_nil]

theorem composeProofs_snoc (w : U ⟶ (L).algebra.carrier) (u : U ⟶ (T).left) :
    (L).concat w (u ≫ (L).singleton) ≫ composeProofs lists R =
      joinPaths lists R (w ≫ composeProofs lists R) (proofFromEmpty lists R u) := by
  rw [composeProofs, ← Category.assoc, StableListAlgebra.concat_reverse, Category.assoc,
    StableListAlgebra.singleton_reverse, StableListAlgebra.singleton_concat, foldProofs_cons, Category.assoc]

@[simp] theorem composeProofs_singleton (u : U ⟶ (T).left) :
    (u ≫ (L).singleton) ≫ composeProofs lists R = proofFromEmpty lists R u := by
  have h := composeProofs_snoc lists R ((L).emptyWord U) u
  simpa only [StableListAlgebra.empty_concat, composeProofs_nil, empty_joinPaths] using h

theorem composeProofs_target : composeProofs lists R ≫ endpoint lists R = (L).mapEntries (lists F) (T).hom := by
  have h : (prod.snd : (⊤_ D) ⨯ (L).algebra.carrier ⟶ _) ≫ foldProofs lists R ≫ endpoint lists R =
      prod.snd ≫ (L).reverse ≫ (L).mapEntries (lists F) (T).hom := by
    apply (L).hom_ext_of_nil_cons
    · intro Z z
      simp only [prod.lift_snd_assoc]
      change (L).emptyWord Z ≫ foldProofs lists R ≫ _ = (L).emptyWord Z ≫ (L).reverse ≫ _
      rw [← Category.assoc, foldProofs_nil, emptyPath_endpoint, ← Category.assoc, StableListAlgebra.empty_reverse,
        StableListAlgebra.empty_mapEntries]
    · intro Z z u w ih
      simp only [prod.lift_snd_assoc] at ih ⊢
      change (L).consEntry u w ≫ foldProofs lists R ≫ _ = (L).consEntry u w ≫ (L).reverse ≫ _
      rw [← Category.assoc, foldProofs_cons, joinPaths_endpoint, proofFromEmpty_endpoint,
        ← Category.assoc ((L).consEntry u w) (L).reverse, StableListAlgebra.consEntry_reverse, StableListAlgebra.concat_mapEntries]
      simp only [Category.assoc, StableListAlgebra.singleton_mapEntries, ih]
  have hh := congrArg (prod.lift (terminal.from (L).algebra.carrier) (𝟙 _) ≫ ·) h
  simp only [prod.lift_snd_assoc, Category.id_comp] at hh
  rw [composeProofs, Category.assoc, hh, ← Category.assoc, StableListAlgebra.reverse_reverse, Category.id_comp]

end CategoricalEssentialIncompleteness.V46.RuleStackPaths
