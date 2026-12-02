module

public import CategoricalEssentialIncompleteness.V46ListAlgebraFunctorComparison
public import CategoricalEssentialIncompleteness.V46StableListsInSlices

/-! # Pullback of the chosen slice list algebra along any base morphism

The two orders of the factors in the chosen pullback are isomorphic.
These isomorphisms commute with the empty path and with adjoining a
letter, hence compare the full list algebras.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.SlicePathLists
open InternalGraphPaths
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {P Q : D} (g : Q ⟶ P)
local notation "K" => Over.pullback g

def pullbackAlphabet (U : Over P) : (K).obj U ≅ alphabet U.hom g :=
  Over.isoMk (pullbackSymmetry U.hom g) (pullbackSymmetry_hom_comp_fst _ _)

omit [FinitaryExtensive D] in
@[reassoc] theorem pullbackAlphabet_value (U : Over P) :
    (pullbackAlphabet g U).hom.left ≫ pullback.snd g U.hom = pullback.fst U.hom g :=
  pullbackSymmetry_hom_comp_snd _ _

omit [FinitaryExtensive D] in
@[reassoc] theorem pullbackMap_value {U V : Over P} (f : U ⟶ V) :
    ((K).map f ≫ (pullbackAlphabet g V).hom).left ≫ pullback.snd g V.hom =
      pullback.fst U.hom g ≫ f.left := by
  rw [Over.comp_left, Category.assoc, pullbackAlphabet_value]
  exact pullback.lift_fst _ _ _

variable (A : Over P) (L : StableListAlgebra A.left) (M : StableListAlgebra P)
local notation "W" => pathFamily A L M
local notation "S" => familyAlgebra A L M
local notation "B" => algebra L M A.hom g
local notation "α" => pullbackAlphabet g A
local notation "ω" => pullbackAlphabet g W

def pullbackListComparison : ListAlgebra.FunctorComparison (K) α S B where
  words := ω
  nil := by
    apply words_ext A L M (Over.mk g)
    refine (pullbackMap_value g (S).nil).trans ?_
    change pullback.fst (⊤_ (Over P)).hom g ≫ (⊤_ (Over P)).hom ≫ identityPath L M A.hom A.hom =
      ((terminalComparison (K)).left ≫ empty L M A.hom g (⊤_ (Over Q)).hom) ≫ pathOf L M A.hom g
    rw [Category.assoc, empty_path]
    simp only [← Category.assoc, pullback.condition, Over.w]
    rfl
  cons := by
    let Z := A ⨯ (S).carrier
    let e : Z ⟶ A := prod.fst
    let w : Z ⟶ (S).carrier := prod.snd
    let e' := (K).map e ≫ (α).hom
    let w' := (K).map w ≫ (ω).hom
    have h : prodComparison (K) A (S).carrier ≫ prod.map (α).hom (ω).hom = prod.lift e' w' := by
      apply prod.hom_ext <;> simp [e', w', e, w]
    rw [← Category.assoc, h]
    apply words_ext A L M (Over.mk g)
    refine (pullbackMap_value g (S).cons).trans (Eq.trans ?_ (lift_cons_path A L M (Over.mk g) e' w').symm)
    change pullback.fst Z.hom g ≫ (familyCons A L M e w).left = _
    simp only [familyCons, Over.homMk_left, precompose_compose]
    apply compose_congr L M
    · exact (pullbackMap_value g w).symm
    · rw [← Category.assoc]
      exact congrArg (· ≫ edgePath L M A.hom A.hom) (pullbackMap_value g e).symm

end CategoricalEssentialIncompleteness.V46.SlicePathLists
