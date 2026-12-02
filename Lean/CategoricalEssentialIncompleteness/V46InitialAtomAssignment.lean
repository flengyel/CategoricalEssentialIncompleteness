/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46SignedFirstOrderAdjunction
public import Mathlib.CategoryTheory.Adjunction.Comma

/-! # The free theory with its atom assignment in Theorem 4.7 -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits
universe v u
namespace CategoricalEssentialIncompleteness.V46.SignedFirstOrder

variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D] {V : D}
  (F : NullaryPresentations V)

/-- Any assignment on the entire atom object determines exactly one logical translation. -/
theorem exists_unique_translation {X : D} (P : FirstOrderPresentation V)
    (f : X ⟶ P.syntaxData.sentenceObject) :
    ∃! σ : (F.presentation X).Translation P,
      NullaryInterpretation.atomSentence (F.syntaxData X) ≫ σ.sentence = f :=
  ⟨F.interpretation P f, F.interpretation_atom P f, fun σ h => F.interpretation_unique P f σ h⟩

/-- The generated consistent theory with its atomic sentence morphism is initial
among consistent theories equipped with an assignment satisfying both signed bounds. -/
def initialAssignment (A : Pair F) :
    IsInitial (StructuredArrow.mk ((adjunction F).unit.app A) : StructuredArrow A (extraction F)) :=
  mkInitialOfLeftAdjoint (extraction F) (adjunction F) A

end CategoricalEssentialIncompleteness.V46.SignedFirstOrder
