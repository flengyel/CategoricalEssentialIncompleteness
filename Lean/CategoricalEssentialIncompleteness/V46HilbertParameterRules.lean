/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ArithmeticIndexedFibersConstructors
public import CategoricalEssentialIncompleteness.V46InferenceTranslation

/-! # Change of parameter in the Hilbert rules of Lemma 9.6 and Proposition 10.7

The logical labels, generalizations and modus ponens instances retain their
formula coordinates. The nonlogical labels use the pullback of the given axiom
subobject along the change of parameter. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.HilbertParameterRules
open ArithmeticIndexedFibers

variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {P Q V F L S : D}
variable (logical : L ⟶ F) (sentence : S ⟶ F) (all : V ⨯ F ⟶ F) (imp : F ⨯ F ⟶ F)
variable (g : Q ⟶ P) (A : Subobject (P ⨯ S))

abbrev pulledAxioms : Subobject (Q ⨯ S) := (Subobject.pullback (prod.map g (𝟙 S))).obj A

abbrev family (W : D) (axioms : Subobject (W ⨯ S)) :=
  ArithmeticIndexedRules.rules W logical sentence axioms.arrow all imp

local notation "R" => family logical sentence all imp P A
local notation "R'" => family logical sentence all imp Q (pulledAxioms g A)

def label : ∀ i : Fin 3, (R').instances i ⟶ (R).instances i :=
  Fin.cases (coprod.map (prod.map g (𝟙 L)) (Subobject.pullbackπ (prod.map g (𝟙 S)) A))
    (Fin.cases (prod.map g (𝟙 (V ⨯ F))) (Fin.cases (prod.map g (𝟙 (F ⨯ F))) (fun i => i.elim0)))

omit [FinitaryExtensive D] in
theorem constantSquare {X Y : D} (f : X ⟶ Y) :
    IsPullback (prod.map g (𝟙 X)) (prod.map (𝟙 Q) f) (prod.map (𝟙 P) f) (prod.map g (𝟙 Y)) := by
  exact SyntacticDerivation.PullbackPowers.product (IsPullback.id_vert g) (IsPullback.id_horiz f)

theorem conclusionSquare (i : Fin 3) : IsPullback (label logical sentence all imp g A i)
    ((R').conclusion i) ((R).conclusion i) (prod.map g (𝟙 F)) := by
  fin_cases i
  · exact binaryPullback (constantSquare g logical)
      ((Subobject.isPullback (prod.map g (𝟙 S)) A).paste_vert (constantSquare g sentence))
  · exact constantSquare g all
  · exact constantSquare g (prod.snd : F ⨯ F ⟶ F)

def change : RuleBaseChange.Data (prod.map g (𝟙 F)) R' R where
  instanceMap := label logical sentence all imp g A
  conclusion := conclusionSquare logical sentence all imp g A
  premises i := by
    fin_cases i
    · exact terminal.hom_ext _ _
    · change prod.lift prod.fst (prod.snd ≫ prod.snd) ≫ prod.map g (𝟙 F) =
        prod.map g (𝟙 (V ⨯ F)) ≫ prod.lift prod.fst (prod.snd ≫ prod.snd)
      apply prod.hom_ext <;> simp
    · change prod.lift (prod.lift prod.fst (prod.snd ≫ prod.fst))
          (prod.lift prod.fst (prod.snd ≫ imp)) ≫
          prod.map (prod.map g (𝟙 F)) (prod.map g (𝟙 F)) =
        prod.map g (𝟙 (F ⨯ F)) ≫ prod.lift (prod.lift prod.fst (prod.snd ≫ prod.fst))
          (prod.lift prod.fst (prod.snd ≫ imp))
      apply prod.hom_ext <;> apply prod.hom_ext <;> simp

def translation : RulePresentation.Translation R' R where
  formula := prod.map g (𝟙 F)
  map := label logical sentence all imp g A
  premises i := ((change logical sentence all imp g A).premises i).symm
  conclusion i := (conclusionSquare logical sentence all imp g A i).w

def comparison : (R).inference ⋙ Over.pullback (prod.map g (𝟙 F)) ≅
    Over.pullback (prod.map g (𝟙 F)) ⋙ (R').inference :=
  RuleBaseChange.comparison _ _ _ (change logical sentence all imp g A)

end CategoricalEssentialIncompleteness.V46.HilbertParameterRules
