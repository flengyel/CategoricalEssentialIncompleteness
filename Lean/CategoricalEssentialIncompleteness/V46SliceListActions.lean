module

public import CategoricalEssentialIncompleteness.V46SlicePathLists
public import CategoricalEssentialIncompleteness.V46PathActionMorphisms

/-! # The action of an indexed alphabet on the values of a slice list algebra -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.SlicePathLists
open InternalGraphPaths
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {E P Q U : D} (L : StableListAlgebra E) (M : StableListAlgebra P) (p : E ⟶ P) (g : Q ⟶ P)
variable (B : ListAlgebra (alphabet p g))

def zeroValue : Q ⟶ B.carrier.left := (terminal.from (Over.mk (𝟙 Q)) ≫ B.nil).left

omit [FinitaryExtensive D] in
@[simp, reassoc] theorem zeroValue_over : zeroValue p g B ≫ B.carrier.hom = 𝟙 Q :=
  Over.w (terminal.from (Over.mk (𝟙 Q)) ≫ B.nil)

def consInput (e : U ⟶ E) (i : U ⟶ B.carrier.left) (h : e ≫ p = i ≫ B.carrier.hom ≫ g) :
    Over.mk (i ≫ B.carrier.hom) ⟶ alphabet p g ⨯ B.carrier :=
  prod.lift (Over.homMk (pullback.lift (i ≫ B.carrier.hom) e ((Category.assoc _ _ _).trans h.symm))
    (pullback.lift_fst _ _ _)) (Over.homMk i rfl)

def consValue (e : U ⟶ E) (i : U ⟶ B.carrier.left) (h : e ≫ p = i ≫ B.carrier.hom ≫ g) :
    U ⟶ B.carrier.left := (consInput p g B e i h ≫ B.cons).left

omit [FinitaryExtensive D] in
@[simp, reassoc] theorem consValue_over (e : U ⟶ E) (i : U ⟶ B.carrier.left) (h) :
    consValue p g B e i h ≫ B.carrier.hom = i ≫ B.carrier.hom := Over.w (consInput p g B e i h ≫ B.cons)

omit [FinitaryExtensive D] in
theorem comp_consValue {Z : D} (k : Z ⟶ U) (e : U ⟶ E) (i : U ⟶ B.carrier.left) (h) :
    k ≫ consValue p g B e i h = consValue p g B (k ≫ e) (k ≫ i) (by simp [h]) := by
  let j : Over.mk ((k ≫ i) ≫ B.carrier.hom) ⟶ Over.mk (i ≫ B.carrier.hom) :=
    Over.homMk k (Category.assoc _ _ _).symm
  have hi : j ≫ consInput p g B e i h = consInput p g B (k ≫ e) (k ≫ i) (by simp [h]) := by
    apply prod.hom_ext
    · apply Over.OverMorphism.ext
      simp only [consInput, Category.assoc, prod.lift_fst, Over.comp_left, Over.homMk_left, j]
      apply pullback.hom_ext <;> simp
    · apply Over.OverMorphism.ext
      simp [consInput, j]
  exact congrArg Over.Hom.left ((Category.assoc j (consInput p g B e i h) B.cons).symm.trans (congrArg (· ≫ B.cons) hi))

/-- Regard the slice algebra as an action of the graph whose arrows are the letters. -/
def graphAction : Action p p (B.carrier.hom ≫ g) where
  act := consValue p g B (pullback.fst _ _) (pullback.snd _ _) pullback.condition
  over := by rw [← Category.assoc, consValue_over, Category.assoc, pullback.condition]

omit [FinitaryExtensive D] in
@[simp] theorem graphAction_apply (e : U ⟶ E) (i : U ⟶ B.carrier.left) (h) :
    (graphAction p g B).applyEdge e i h = consValue p g B e i h := by
  rw [Action.applyEdge]
  change _ ≫ consValue p g B _ _ _ = _
  simp only [comp_consValue, pullback.lift_fst, pullback.lift_snd]

/-- A loop fixes a point of the parameter over its vertex. -/
def parameterAction : Action p p g := ⟨pullback.snd _ _, pullback.condition.symm⟩

omit [FinitaryExtensive D] in
@[simp] theorem parameterAction_apply (e : U ⟶ E) (q : U ⟶ Q) (h) :
    (parameterAction p g).applyEdge e q h = q := pullback.lift_snd _ _ _

theorem parameterAction_path : Action.actPath L M (parameterAction p g) = Action.value L M := by
  symm
  apply Action.actPath_unique L M (parameterAction p g)
  · intros; rfl
  · intro Z a e w h
    simp [Action.advanceCons]

theorem parameterAction_evaluate (v : U ⟶ paths L M p p) (q : U ⟶ Q) (h) :
    Action.evaluate L M (parameterAction p g) v q h = q := by
  rw [Action.evaluate, parameterAction_path, Action.make_value]

theorem graphAction_preserves (v : U ⟶ paths L M p p) (i : U ⟶ B.carrier.left) (h) :
    Action.evaluate L M (graphAction p g B) v i h ≫ B.carrier.hom = i ≫ B.carrier.hom := by
  rw [Action.evaluate_map L M (graphAction p g B) (parameterAction p g) B.carrier.hom rfl
    (by intro Z e z h; simp), parameterAction_evaluate]

/-- Evaluate the path in a generalized fiber on the empty value of its slice algebra. -/
def fold : words L M p g ⟶ B.carrier :=
  Over.homMk (Action.evaluate L M (graphAction p g B) (pathOf L M p g)
    ((words L M p g).hom ≫ zeroValue p g B) (by simp [pathOf_source, zeroValue_over_assoc]))
    (by rw [graphAction_preserves, Category.assoc, zeroValue_over, Category.comp_id])

end CategoricalEssentialIncompleteness.V46.SlicePathLists
