/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46OpposingDerivationCover

/-! # Applications of a common regular cover for opposing sentence derivations -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.FiniteSupportConsistency

variable {D : Type u} [Category.{v} D] [Regular D]
variable [FinitaryExtensive D]

example {V X : D} (F : NullaryPresentations V)
    (a b : Subobject X) (L : StableListAlgebra X) (E : DecidableVariables X)
    (La : StableListAlgebra (a : D)) (Lb : StableListAlgebra (b : D))
    (initial : IsInitial (SignedSupportSoundness.parameterizedProofs F a b L)) (hd : a ⊓ b = ⊥) :
    (F.presentation X).Consistent (SignedFirstOrder.theory F a b).val :=
  signed_consistent_by_common_cover (F := F) (a := a) (b := b) (L := L) (E := E)
    (La := La) (Lb := Lb) (initial := initial) (hd := hd)

end CategoricalEssentialIncompleteness.V46.FiniteSupportConsistency

open CategoricalEssentialIncompleteness.V46.FiniteSupportConsistency
#print axioms two_conclusions_on_cover
#print axioms opposing_conclusions_on_cover
#print axioms initial_of_boolean_equality_on_cover
#print axioms image_consistent_by_common_cover
#print axioms signed_consistent_by_common_cover
