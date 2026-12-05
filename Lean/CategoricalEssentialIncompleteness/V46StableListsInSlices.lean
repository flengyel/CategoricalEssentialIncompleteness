module

public import CategoricalEssentialIncompleteness.V46SliceListBaseChange

/-! # Parameter-stable lists in an arbitrary starting slice

The equivalence from the iterated slice over a parameter to the slice over
its domain identifies the chosen list constructors with the path constructors.
Initiality therefore holds against all families in the iterated slice.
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
variable {P : D} (A : Over P) (L : StableListAlgebra A.left) (M : StableListAlgebra P) (Q : Over P)

local notation "F" => CategoryTheory.Equivalence.functor (Over.iteratedSliceEquiv Q)
local notation "S" => parameterAlgebra A L M Q
local notation "R" => algebra L M A.hom Q.hom
local notation "W" => pathFamily A L M
local notation "η" => familyIso Q A
local notation "ω" => familyIso Q W

omit [FinitaryExtensive D] in
theorem map_family_snd {T : Over Q} (U : Over P) (k : T ⟶ constantFamily Q U) :
    ((F).map k ≫ (familyIso Q U).hom).left ≫ pullback.snd Q.hom U.hom =
      k.left.left ≫ (prod.snd : Q ⨯ U ⟶ U).left :=
  (Category.assoc k.left.left (familyIso Q U).hom.left (pullback.snd Q.hom U.hom)).trans
    (congrArg (k.left.left ≫ ·) (familyIso_snd Q U))

theorem compare_nil : (F).map (S).nil ≫ (ω).hom = terminalComparison F ≫ (R).nil := by
  apply words_ext A L M Q
  rw [parameterNil_path]
  change _ = ((terminalComparison F).left ≫ empty L M A.hom Q.hom (⊤_ (Over Q.left)).hom) ≫
    pathOf L M A.hom Q.hom
  let t := terminalComparison (F)
  have ht : t.left ≫ (⊤_ (Over Q.left)).hom = (⊤_ (Over Q)).hom.left := Over.w t
  symm
  calc
    _ = t.left ≫ (empty L M A.hom Q.hom (⊤_ (Over Q.left)).hom ≫ pathOf L M A.hom Q.hom) :=
      Category.assoc _ _ _
    _ = t.left ≫ ((⊤_ (Over Q.left)).hom ≫ Q.hom) ≫ identityPath L M A.hom A.hom :=
      congrArg (t.left ≫ ·) (empty_path _ _ _ _ _)
    _ = _ := by simp only [← Category.assoc, ht]

theorem compare_cons : (F).map (S).cons ≫ (ω).hom = prodComparison F (constantFamily Q A) (S).carrier ≫
    prod.map (η).hom (ω).hom ≫ (R).cons := by
  let Z := constantFamily Q A ⨯ (S).carrier
  let e : Z ⟶ constantFamily Q A := prod.fst
  let w : Z ⟶ (S).carrier := prod.snd
  let e' := (F).map e ≫ (η).hom
  let w' := (F).map w ≫ (ω).hom
  have h : prodComparison F (constantFamily Q A) (S).carrier ≫ prod.map (η).hom (ω).hom = prod.lift e' w' := by
    apply prod.hom_ext <;> simp [e', w', e, w]
  rw [← Category.assoc, h]
  apply words_ext A L M Q
  rw [lift_cons_path]
  rw [Over.comp_left, Category.assoc]
  change (S).cons.left.left ≫ (ω).hom.left ≫ pullback.snd Q.hom (W).hom = _
  rw [familyIso_snd, ← Over.comp_left]
  apply (congrArg Over.Hom.left (paramCons_value A L M Q)).trans
  change (familyCons A L M (e.left ≫ prod.snd) (w.left ≫ prod.snd)).left = _
  unfold familyCons
  simp only [Over.homMk_left]
  apply compose_congr L M
  · change _ = ((F).map w ≫ (ω).hom).left ≫ pullback.snd Q.hom (W).hom
    exact (map_family_snd Q W w).symm
  · apply congrArg (· ≫ edgePath L M A.hom A.hom)
    change _ = ((F).map e ≫ (η).hom).left ≫ pullback.snd Q.hom A.hom
    exact (map_family_snd Q A e).symm

/-- Pulling back the path constructors to a parameter in the slice preserves their initiality. -/
def initialWithParameters : IsInitial ((familyAlgebra A L M).withParameters Q).asAlgebra :=
  initialOfComparison (Over.iteratedSliceEquiv Q) η S R ω (compare_nil A L M Q)
    (compare_cons A L M Q) (initial L M A.hom Q.hom)

/-- Lists in the original category supply parameter-stable lists in each of its slices. -/
def stable : StableListAlgebra A where
  algebra := familyAlgebra A L M
  initial := SyntacticLists.Transport.initialOfTerminalParameters _ (initialWithParameters A L M _)
  stable := initialWithParameters A L M

end CategoricalEssentialIncompleteness.V46.SlicePathLists
