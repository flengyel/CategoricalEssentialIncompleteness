module

public import CategoricalEssentialIncompleteness.V46SyntaxInputComparison
public import CategoricalEssentialIncompleteness.V46SyntaxRuleInputMaps

/-! # Recovering a pair of objects from their two sort fibers

Finite extensivity identifies the fibers of the tagged coproduct with its
two summands. Under these identifications a morphism of pairs induces its
given component on each sort.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]

def sortPairMap {Q S : Over (sorts D)} (h : Q ⟶ S) : sortPair Q ⟶ sortPair S :=
  (fiberMap h .term, fiberMap h .formula)

def glueFunctor : D × D ⥤ Over (sorts D) where
  obj := glue
  map {X Y} f := Over.homMk (coprod.map f.1 f.2) (by
    apply coprod.hom_ext
    · simp only [glue, tag, Over.mk_hom, coprod.inl_map_assoc, coprod.inl_desc]
      rw [← Category.assoc]
      exact congrArg (· ≫ point .term) (terminalIsTerminal.hom_ext _ _)
    · simp only [glue, tag, Over.mk_hom, coprod.inr_map_assoc, coprod.inr_desc]
      rw [← Category.assoc]
      exact congrArg (· ≫ point .formula) (terminalIsTerminal.hom_ext _ _))
  map_id X := by apply Over.OverMorphism.ext; exact coprod.map_id_id
  map_comp f g := by apply Over.OverMorphism.ext; exact (coprod.map_map _ _ _ _).symm

theorem tag_eq (X : D × D) : tag X = coprod.map (terminal.from X.1) (terminal.from X.2) := by
  apply coprod.hom_ext <;> simp [tag, point]

theorem gluePullbacks (X : D × D) :
    IsPullback (coprod.inl : X.1 ⟶ X.1 ⨿ X.2) (terminal.from X.1) (tag X) (point .term) ∧
      IsPullback (coprod.inr : X.2 ⟶ X.1 ⨿ X.2) (terminal.from X.2) (tag X) (point .formula) := by
  rw [tag_eq]
  exact ArithmeticIndexedFibers.map_coprod_pullbacks _ _
    (Over.mk (terminal.from X.1)) (Over.mk (terminal.from X.2))

def splitGlue (X : D × D) : categoryEquivalence.functor.obj (glue X) ≅ X :=
  Iso.prod (gluePullbacks X).1.isoPullback.symm (gluePullbacks X).2.isoPullback.symm

@[reassoc] theorem splitGlue_inl (X : D × D) :
    (splitGlue X).hom.1 ≫ coprod.inl = fiberInclusion (glue X) .term :=
  (gluePullbacks X).1.isoPullback_inv_fst

@[reassoc] theorem splitGlue_inr (X : D × D) :
    (splitGlue X).hom.2 ≫ coprod.inr = fiberInclusion (glue X) .formula :=
  (gluePullbacks X).2.isoPullback_inv_fst

theorem splitGlue_natural {X Y : D × D} (f : X ⟶ Y) :
    categoryEquivalence.functor.map (glueFunctor.map f) ≫ (splitGlue Y).hom = (splitGlue X).hom ≫ f := by
  apply Prod.ext
  · change fiberMap (glueFunctor.map f) .term ≫ (splitGlue Y).hom.1 = (splitGlue X).hom.1 ≫ f.1
    apply (cancel_mono (coprod.inl : Y.1 ⟶ Y.1 ⨿ Y.2)).mp
    rw [Category.assoc, splitGlue_inl, fiberMap_inclusion (Q := glue X) (S := glue Y) (glueFunctor.map f) .term, Category.assoc, ← coprod.inl_map f.1 f.2,
      splitGlue_inl_assoc]
    rfl
  · change fiberMap (glueFunctor.map f) .formula ≫ (splitGlue Y).hom.2 = (splitGlue X).hom.2 ≫ f.2
    apply (cancel_mono (coprod.inr : Y.2 ⟶ Y.1 ⨿ Y.2)).mp
    rw [Category.assoc, splitGlue_inr, fiberMap_inclusion (Q := glue X) (S := glue Y) (glueFunctor.map f) .formula, Category.assoc, ← coprod.inr_map f.1 f.2,
      splitGlue_inr_assoc]
    rfl

end CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
