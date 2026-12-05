module

public import CategoricalEssentialIncompleteness.V46SyntaxMappedFibers

/-! # Comparison of the mapped input of each individual syntax constructor -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v v' u u'
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
open FiniteRuleTransport
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
variable [Regular C] [FinitaryExtensive C] [Regular D] [FinitaryExtensive D]
variable (K : C ⥤ D) [PreservesFiniteLimits K] [PreservesFiniteCoproducts K]
variable (V : C) (σ π : ℕ → C) {d : ℕ} (Q : Over (sorts C))
local notation "v₀" => K.obj V
local notation "σ₀" => fun n => K.obj (σ n)
local notation "π₀" => fun n => K.obj (π n)
local notation "Q₀" => mappedFamily K Q
local notation "R" => rules V σ π d
local notation "S" => rules v₀ (σ₀) (π₀) d

theorem mappedInput_constructor (t : Constructor d) :
    K.map (inputConstructor V σ π Q t.index t.inArity) ≫ (mappedInputIso K V σ π Q t.index).hom =
      (rawMonomialIso K V σ π Q t).hom ≫ inputConstructor v₀ (σ₀) (π₀) (Q₀) t.index t.inArity := by
  apply pullback.hom_ext
  · rw [Category.assoc, mappedInput_instance, ← K.map_comp_assoc, inputConstructor_fst, K.map_comp,
      Category.assoc, instancesIso_constructor, Category.assoc, inputConstructor_fst]
    have z : (rawMonomialIso K V σ π Q t).hom ≫ prod.fst = K.map prod.fst ≫ (coefficientIso K V σ π t).hom := by
      simp [rawMonomialIso]
    exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ includeConstructor v₀ (σ₀) (π₀) t.inArity) z.symm).trans (Category.assoc _ _ _)))
  · rw [Category.assoc, mappedInput_values, ← K.map_comp_assoc, inputConstructor_snd, Category.assoc, inputConstructor_snd]
    change K.map (prod.snd ≫ finitePowerMap (fiberInclusion Q t.input) t.arity) ≫ (powerIso K Q.left t.arity).hom =
      (rawMonomialIso K V σ π Q t).hom ≫ prod.snd ≫ finitePowerMap (fiberInclusion (Q₀) t.input) t.arity
    simp only [rawMonomialIso, Iso.trans_hom, asIso_hom, prod.mapIso_hom, Category.assoc, prod.map_snd_assoc,
      prodComparison_snd_assoc, fiberTuple_inclusion, K.map_comp]

@[reassoc] theorem mappedRuleConstructor (t : Constructor d) :
    K.map (ruleConstructor V σ π Q t) ≫ (mappedAllInputsIso K V σ π Q d).hom =
      (rawMonomialIso K V σ π Q t).hom ≫ ruleConstructor v₀ (σ₀) (π₀) (Q₀) t := by
  rw [ruleConstructor, K.map_comp, Category.assoc, mappedAllInputs_iota, ← Category.assoc, mappedInput_constructor, Category.assoc]
  rfl

local instance (d : ℕ) : IsIso (translation K V σ π d).formula := (sortsIso K).isIso_hom
local instance (d : ℕ) (i : Fin (max d 2+1)) : IsIso ((translation K V σ π d).map i) := (instancesIso K V σ π i).isIso_hom

def imageAlgebra (A : Endofunctor.Algebra (R).inference) : Endofunctor.Algebra (S).inference :=
  ForwardRuleRelabelling.relabelAlgebra (translation K V σ π d) (FiniteInferenceEvaluation.algebra K (R) A)

def imageInitial {L : (X : C) → StableListAlgebra X} {M : (Y : D) → StableListAlgebra Y}
    (preserves : PreservesListAlgebras K L M) (A : Endofunctor.Algebra (R).inference) (hi : IsInitial A) :
    IsInitial (imageAlgebra K V σ π A) :=
  ForwardRuleRelabelling.relabelInitial (translation K V σ π d) _ (RuleStackBaseChange.initial preserves (R) A hi)

@[reassoc] theorem mappedAllInputs_structure (A : Endofunctor.Algebra (R).inference) :
    (mappedAllInputsIso K V σ π A.a d).hom ≫ (imageAlgebra K V σ π A).str.left = K.map A.str.left := by
  let B := FiniteInferenceEvaluation.algebra K (R) A
  let e := (FiniteInferenceEvaluation.sumIso K (R) A.a).hom
  have hr := ForwardRuleRelabelling.relabel_structure (translation K V σ π d) B
  refine (Category.assoc _ _ _).trans ((congrArg (e ≫ ·) hr).trans ?_)
  change (FiniteInferenceEvaluation.sumIso K (R) A.a).hom ≫ (FiniteInferenceEvaluation.sumIso K (R) A.a).inv ≫ K.map A.str.left = _
  rw [Iso.hom_inv_id_assoc]

end CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
