module

public import CategoricalEssentialIncompleteness.V46SliceListFolds

/-! # Slice list folds preserve nil and cons -/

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

theorem add_congr {e e' : U ⟶ E} {v v' : U ⟶ (words L M p g).left} (he : e = e') (hv : v = v') {h h'} :
    add L M p g e v h = add L M p g e' v' h' := by subst e'; subst v'; rfl

theorem comp_add {Z : D} (k : Z ⟶ U) (e : U ⟶ E) (w : U ⟶ (words L M p g).left) (h) :
    k ≫ add L M p g e w h = add L M p g (k ≫ e) (k ≫ w) (by simpa [← Category.assoc] using congrArg (k ≫ ·) h) := by
  apply pullback.hom_ext
  · change (k ≫ add L M p g e w h) ≫ (words L M p g).hom = _ ≫ (words L M p g).hom
    rw [Category.assoc, add_parameter, add_parameter, Category.assoc]
  · change (k ≫ add L M p g e w h) ≫ pathOf L M p g = _ ≫ pathOf L M p g
    rw [Category.assoc, add_path, add_path, precompose_compose]
    exact compose_congr L M (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm

omit [FinitaryExtensive D] in
theorem consInput_letter (e : U ⟶ E) (a : U ⟶ B.carrier.left) (h) :
    (consInput p g B e a h).left ≫ (prod.fst : alphabet p g ⨯ B.carrier ⟶ alphabet p g).left ≫
      pullback.snd g p = e := by
  rw [← Category.assoc, ← Over.comp_left, consInput, prod.lift_fst]
  exact pullback.lift_snd _ _ _

omit [FinitaryExtensive D] in
theorem consInput_value (e : U ⟶ E) (a : U ⟶ B.carrier.left) (h) :
    (consInput p g B e a h).left ≫ (prod.snd : alphabet p g ⨯ B.carrier ⟶ B.carrier).left = a := by
  rw [← Over.comp_left, consInput, prod.lift_snd]
  rfl

theorem letter_parameter {Z : Over Q} (e : Z ⟶ alphabet p g) (w : Z ⟶ words L M p g) :
    (e.left ≫ pullback.snd g p) ≫ p = (w.left ≫ (words L M p g).hom) ≫ g := by
  rw [Category.assoc, ← pullback.condition, ← Category.assoc]
  exact congrArg (· ≫ g) ((Over.w e).trans (Over.w w).symm)

theorem consValue_paths (e : U ⟶ E) (w : U ⟶ (words L M p g).left) (h) :
    consValue p g (algebra L M p g) e w h = add L M p g e w (h.trans (Category.assoc _ _ _).symm) := by
  let Z := alphabet p g ⨯ words L M p g
  let a : Z ⟶ alphabet p g := prod.fst
  let b : Z ⟶ words L M p g := prod.snd
  change (consInput p g (algebra L M p g) e w h).left ≫
    add L M p g (a.left ≫ pullback.snd g p) b.left (letter_parameter L M p g a b) = _
  rw [comp_add]
  exact add_congr L M p g (consInput_letter p g (algebra L M p g) e w h) (consInput_value p g (algebra L M p g) e w h)

omit [FinitaryExtensive D] in
theorem zeroValue_nil : (⊤_ (Over Q)).hom ≫ zeroValue p g B = B.nil.left := by
  let a : ⊤_ (Over Q) ⟶ Over.mk (𝟙 Q) := Over.homMk _ (Category.comp_id _)
  have h : a ≫ terminal.from (Over.mk (𝟙 Q)) = 𝟙 _ := terminalIsTerminal.hom_ext _ _
  simpa only [Over.comp_left, Over.id_left, Category.id_comp, Category.assoc, a, zeroValue, Over.homMk_left]
    using congrArg (fun m => (m ≫ B.nil).left) h

theorem fold_nil :
    (algebra L M p g).nil ≫ fold L M p g B = B.nil := by
  apply Over.OverMorphism.ext
  change empty L M p g (⊤_ (Over Q)).hom ≫ (fold L M p g B).left = _
  rw [fold_empty, zeroValue_nil]

theorem fold_cons :
    (algebra L M p g).cons ≫ fold L M p g B = prod.map (𝟙 (alphabet p g)) (fold L M p g B) ≫ B.cons := by
  let Z := alphabet p g ⨯ words L M p g
  let e : Z ⟶ alphabet p g := prod.fst
  let w : Z ⟶ words L M p g := prod.snd
  apply Over.OverMorphism.ext
  change add L M p g (e.left ≫ pullback.snd g p) w.left (letter_parameter L M p g e w) ≫ (fold L M p g B).left = _
  rw [fold_add]
  have q := consValue_lift p g B e (w ≫ fold L M p g B)
  have he : prod.lift e (w ≫ fold L M p g B) = prod.map (𝟙 (alphabet p g)) (fold L M p g B) := by
    apply prod.hom_ext <;> simp [e, w]
  rw [he] at q
  exact q

end CategoricalEssentialIncompleteness.V46.SlicePathLists
