/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module
public import CategoricalEssentialIncompleteness.V46ArithmeticIndexedFibersInference
public import CategoricalEssentialIncompleteness.V46InferenceTranslation

/-! # The structure morphism of a derivation algebra after base change -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.ArithmeticIndexedFibers.RuleBaseChange
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {F F' : D} {N : ℕ} {j : F' ⟶ F}
variable {R' : RulePresentation F' N} {R : RulePresentation F N}
variable (h : Data j R' R)

def Data.translation : RulePresentation.Translation R' R where
  formula := j
  map := h.instanceMap
  premises i := (h.premises i).symm
  conclusion i := (h.conclusion i).w

omit [FinitaryExtensive D] in
theorem Data.mapRule_eq (B : Over F) (i : Fin (N+1)) :
    h.translation.mapRule (pullback.fst B.hom j) pullback.condition i = inputComponent j R' R h B i := by
  apply pullback.hom_ext
  · rw [RulePresentation.Translation.mapRule_fst,inputComponent_fst]
    rfl
  · rw [RulePresentation.Translation.mapRule_snd,inputComponent_snd]

theorem Data.reindex_structure (B : Endofunctor.Algebra R.inference) :
    (h.translation.reindexAlgebra B).str = (componentIso j R' R h B.a).hom ≫ (Over.pullback j).map B.str := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change (h.translation.reindexAlgebra B).str.left ≫ pullback.fst B.a.hom j =
      ((componentIso j R' R h B.a).hom.left ≫ ((Over.pullback j).map B.str).left) ≫ pullback.fst B.a.hom j
    have hf : ((Over.pullback j).map B.str).left ≫ pullback.fst B.a.hom j =
        pullback.fst (R.inference.obj B.a).hom j ≫ B.str.left := by simp [Over.pullback]
    erw [h.translation.reindexAlgebra_str_fst B,Category.assoc,hf,
      ← Category.assoc,componentIso_input]
    congr 1
  · exact (Over.w _).trans (Over.w _).symm

theorem Data.reindex_structure_isIso (B : Endofunctor.Algebra R.inference) [IsIso B.str] :
    IsIso (h.translation.reindexAlgebra B).str := by rw [h.reindex_structure]; infer_instance

end CategoricalEssentialIncompleteness.V46.ArithmeticIndexedFibers.RuleBaseChange
