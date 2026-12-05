/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46TranslationFormulaClosure

/-! # Applications of rule closure under inverse image of a logical translation -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.FirstOrderPresentation.Translation

variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {V : D} {P Q : FirstOrderPresentation V} (σ : Translation P Q)

example (T : Q.Theories) :
    FirstOrderReflection.generated P.proofs ((Subobject.pullback σ.sentence).obj T.val) =
      (Subobject.pullback σ.sentence).obj T.val :=
  inverse_closed_by_formulaTheory (σ := σ) (T := T)

end CategoricalEssentialIncompleteness.V46.FirstOrderPresentation.Translation

open CategoricalEssentialIncompleteness.V46.FirstOrderPresentation.Translation
#print axioms rulePremise_le_conclusion
#print axioms rulePremise_le_after_translation
#print axioms nullary_premise_top
#print axioms formulaTheory_inverse_image
#print axioms sentence_pullback_formula_inverse
#print axioms inverse_closed_by_formulaTheory
