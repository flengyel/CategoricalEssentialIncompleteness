module

public import CategoricalEssentialIncompleteness.V46SliceListInitiality
public import CategoricalEssentialIncompleteness.V46SyntacticListsTransport
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products

/-! # Fiberwise lists under the iterated-slice equivalence

For a family of letters over a base, take paths in its graph of loops.
Its pullback to a new base has the same empty path and edge-append
constructors as the list algebra of the pulled-back letters.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v v' u u'
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.SlicePathLists

section Comparison
variable {C : Type u} [Category.{v} C] [HasFiniteProducts C] [HasFiniteCoproducts C]
variable {D : Type u'} [Category.{v'} D] [HasFiniteProducts D] [HasFiniteCoproducts D]
variable (E : C ≌ D) {X : C} {Y : D} (e : E.functor.obj X ≅ Y)
variable (A : ListAlgebra X) (B : ListAlgebra Y) (w : E.functor.obj A.carrier ≅ B.carrier)

/-- A comparison preserving both constructors reflects initiality across an equivalence. -/
def initialOfComparison
    (hn : E.functor.map A.nil ≫ w.hom = terminalComparison E.functor ≫ B.nil)
    (hc : E.functor.map A.cons ≫ w.hom = prodComparison E.functor X A.carrier ≫
      prod.map e.hom w.hom ≫ B.cons) (hB : IsInitial B.asAlgebra) : IsInitial A.asAlgebra := by
  let K := SyntacticLists.Transport.mappedListAlgebra E X Y e A
  have hn' : K.nil ≫ w.hom = B.nil := by
    change (inv (terminalComparison E.functor) ≫ E.functor.map A.nil) ≫ w.hom = _
    rw [Category.assoc, hn, IsIso.inv_hom_id_assoc]
  have hc' : K.cons ≫ w.hom = prod.map (𝟙 Y) w.hom ≫ B.cons := by
    change (prod.map e.inv (𝟙 _) ≫ inv (prodComparison E.functor X A.carrier) ≫
      E.functor.map A.cons) ≫ w.hom = _
    simp only [Category.assoc, hc, IsIso.inv_hom_id_assoc, prod.map_map_assoc,
      e.inv_hom_id, Category.id_comp]
  let i := SyntacticLists.Transport.constructorsIso K B w hn' hc'
  let j := SyntacticLists.Transport.mappedListIso E X Y e A
  exact (AlgebraTransport.initialIff E (SyntacticLists.Transport.polynomialIso E X Y e) A.asAlgebra).symm
    (hB.ofIso (j ≪≫ i).symm)

end Comparison

open InternalGraphPaths
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {P : D} (A : Over P) (L : StableListAlgebra A.left) (M : StableListAlgebra P)

abbrev pathFamily : Over P := Over.mk (source L M A.hom A.hom)

/-- The empty list over a base point is its identity path. -/
def familyNil : ⊤_ (Over P) ⟶ pathFamily A L M :=
  Over.homMk ((⊤_ (Over P)).hom ≫ identityPath L M A.hom A.hom) (by simp [pathFamily])

/-- A letter acts on a path of loops over the same point by appending its edge. -/
def familyCons {Z : Over P} (e : Z ⟶ A) (w : Z ⟶ pathFamily A L M) : Z ⟶ pathFamily A L M :=
  Over.homMk (compose L M A.hom A.hom w.left (e.left ≫ edgePath L M A.hom A.hom) (by
    rw [← endpoints_eq L M A.hom, Category.assoc, edge_source]
    exact (Over.w w).trans (Over.w e).symm)) (by
    change _ ≫ source L M A.hom A.hom = _
    rw [compose_source]
    exact Over.w w)

def familyAlgebra : ListAlgebra A where
  carrier := pathFamily A L M
  nil := familyNil A L M
  cons := familyCons A L M prod.fst prod.snd

theorem familyCons_lift {Z : Over P} (e : Z ⟶ A) (w : Z ⟶ pathFamily A L M) :
    prod.lift e w ≫ (familyAlgebra A L M).cons = familyCons A L M e w := by
  apply Over.OverMorphism.ext
  change (prod.lift e w).left ≫ (familyCons A L M prod.fst prod.snd).left = _
  simp only [familyCons, Over.homMk_left, precompose_compose]
  apply compose_congr L M
  · change (prod.lift e w ≫ prod.snd).left = _
    rw [prod.lift_snd]
  · rw [← Category.assoc, ← Over.comp_left, prod.lift_fst]

variable (Q : Over P)

-- The first projection to the parameter compares the chosen product with the pullback.
def familyIso (U : Over P) :
    (Over.iteratedSliceEquiv Q).functor.obj (constantFamily Q U) ≅ alphabet U.hom Q.hom :=
  Over.isoMk (Over.prodLeftIsoPullback Q U) (Over.prodLeftIsoPullback_hom_fst _ _)

omit [FinitaryExtensive D] in
@[simp, reassoc] theorem familyIso_snd (U : Over P) :
    (familyIso Q U).hom.left ≫ pullback.snd Q.hom U.hom = (prod.snd : Q ⨯ U ⟶ U).left :=
  Over.prodLeftIsoPullback_hom_snd _ _

def parameterAlgebra := (familyAlgebra A L M).withParameters Q

theorem parameterNil_path :
    (((Over.iteratedSliceEquiv Q).functor.map (parameterAlgebra A L M Q).nil ≫
      (familyIso Q (pathFamily A L M)).hom).left ≫ pathOf L M A.hom Q.hom) =
      ((⊤_ (Over Q)).hom.left ≫ Q.hom) ≫ identityPath L M A.hom A.hom := by
  rw [Over.comp_left, Category.assoc]
  change (parameterAlgebra A L M Q).nil.left.left ≫ (familyIso Q (pathFamily A L M)).hom.left ≫
    pullback.snd Q.hom (pathFamily A L M).hom = _
  rw [familyIso_snd, ← Over.comp_left]
  change (prod.lift _ _ ≫ prod.snd : (⊤_ (Over Q)).left ⟶ pathFamily A L M).left = _
  rw [prod.lift_snd]
  change (terminal.from (⊤_ (Over Q)).left).left ≫ (⊤_ (Over P)).hom ≫ identityPath L M A.hom A.hom = _
  rw [← Category.assoc, Over.w]
  exact congrArg (· ≫ _) (Over.w (⊤_ (Over Q)).hom).symm

theorem paramCons_value :
    ((parameterAlgebra A L M Q).cons.left ≫ prod.snd) =
      familyCons A L M
        ((prod.fst : constantFamily Q A ⨯ constantFamily Q (pathFamily A L M) ⟶ _).left ≫ prod.snd)
        ((prod.snd : constantFamily Q A ⨯ constantFamily Q (pathFamily A L M) ⟶ _).left ≫ prod.snd) := by
  change prod.lift _ _ ≫ prod.snd = _
  rw [prod.lift_snd, familyCons_lift]
  rfl

theorem lift_cons_path {Z : Over Q.left} (e : Z ⟶ alphabet A.hom Q.hom)
    (w : Z ⟶ words L M A.hom Q.hom) :
    (prod.lift e w ≫ (algebra L M A.hom Q.hom).cons).left ≫ pathOf L M A.hom Q.hom =
    compose L M A.hom A.hom (w.left ≫ pathOf L M A.hom Q.hom)
      ((e.left ≫ pullback.snd Q.hom A.hom) ≫ edgePath L M A.hom A.hom) (by
        rw [← endpoints_eq L M A.hom]
        simpa only [Category.assoc, pathOf_source, edge_source] using (letter_parameter L M A.hom Q.hom e w).symm) := by
  have q := consValue_lift A.hom Q.hom (algebra L M A.hom Q.hom) e w
  rw [consValue_paths] at q
  exact (congrArg (· ≫ pathOf L M A.hom Q.hom) q.symm).trans (add_path L M A.hom Q.hom _ _ _)

theorem words_ext {Z : Over Q.left} {f h : Z ⟶ words L M A.hom Q.hom}
    (hf : f.left ≫ pathOf L M A.hom Q.hom = h.left ≫ pathOf L M A.hom Q.hom) : f = h := by
  apply Over.OverMorphism.ext
  exact pullback.hom_ext ((Over.w f).trans (Over.w h).symm) hf

end CategoricalEssentialIncompleteness.V46.SlicePathLists
