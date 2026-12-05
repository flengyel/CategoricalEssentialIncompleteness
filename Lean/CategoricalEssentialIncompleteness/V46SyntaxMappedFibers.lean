module

public import CategoricalEssentialIncompleteness.V46InferenceIsomorphicRules

/-! # The two fibers and typed tuples of a reindexed judgment family -/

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

def mappedFamily (Q : Over (sorts C)) : Over (sorts D) := Over.mk (K.map Q.hom ≫ (sortsIso K).hom)

def mappedFiberIso (Q : Over (sorts C)) (s : SortName) : K.obj (fiber Q s) ≅ fiber (mappedFamily K Q) s :=
  PreservesPullback.iso K Q.hom (point s) ≪≫ asIso (pullback.map _ _ _ _ (𝟙 _) (terminalComparison K) (sortsIso K).hom
    (by simp [mappedFamily]) (map_point K s))

@[reassoc] theorem mappedFiber_inclusion (Q : Over (sorts C)) (s : SortName) :
    (mappedFiberIso K Q s).hom ≫ fiberInclusion (mappedFamily K Q) s = K.map (fiberInclusion Q s) := by
  simp [mappedFiberIso, fiberInclusion]

def mappedSortPair (Q : Over (sorts C)) : (K.prod K).obj (sortPair Q) ≅ sortPair (mappedFamily K Q) :=
  Iso.prod (mappedFiberIso K Q .term) (mappedFiberIso K Q .formula)

def fiberTupleIso (Q : Over (sorts C)) (s : SortName) (n : ℕ) :
    K.obj (finitePower (fiber Q s) n) ≅ finitePower (fiber (mappedFamily K Q) s) n :=
  powerIso K _ n ≪≫ ForwardRuleRelabelling.powerIsoOfIso (mappedFiberIso K Q s) n

theorem fiberTuple_inclusion (Q : Over (sorts C)) (s : SortName) (n : ℕ) :
    (fiberTupleIso K Q s n).hom ≫ finitePowerMap (fiberInclusion (mappedFamily K Q) s) n =
      K.map (finitePowerMap (fiberInclusion Q s) n) ≫ (powerIso K Q.left n).hom := by
  change ((powerIso K (fiber Q s) n).hom ≫ finitePowerMap (mappedFiberIso K Q s).hom n) ≫ _ = _
  rw [Category.assoc, ← finitePowerMap_comp, mappedFiber_inclusion, power_naturality]

variable (V : C) (σ π : ℕ → C) {d : ℕ}
local notation "v₀" => K.obj V
local notation "σ₀" => fun n => K.obj (σ n)
local notation "π₀" => fun n => K.obj (π n)
local notation "R" => rules V σ π d
local notation "S" => rules v₀ (σ₀) (π₀) d

def rawMonomialIso (Q : Over (sorts C)) (t : Constructor d) :
    K.obj (inputMonomial V σ π Q t) ≅ inputMonomial v₀ (σ₀) (π₀) (mappedFamily K Q) t :=
  asIso (prodComparison K _ _) ≪≫ prod.mapIso (coefficientIso K V σ π t) (fiberTupleIso K Q t.input t.arity)

local instance translation_iso_base (d : ℕ) : IsIso (translation K V σ π d).formula :=
  (sortsIso K).isIso_hom
local instance translation_iso_label (d : ℕ) (i : Fin (max d 2+1)) : IsIso ((translation K V σ π d).map i) :=
  (instancesIso K V σ π i).isIso_hom

def mappedInputIso (Q : Over (sorts C)) (i : Fin (max d 2+1)) :
    K.obj ((R).ruleObject Q i) ≅ (S).ruleObject (mappedFamily K Q) i :=
  ruleObjectIso K (R) Q i ≪≫ ForwardRuleRelabelling.relabelBranchIso (translation K V σ π d) ((Over.post K).obj Q) i

@[reassoc] theorem mappedInput_instance (Q : Over (sorts C)) (i : Fin (max d 2+1)) :
    (mappedInputIso K V σ π Q i).hom ≫ pullback.fst _ _ = K.map (pullback.fst _ _) ≫ (instancesIso K V σ π i).hom := by
  let e := (ruleObjectIso K (R) Q i).hom
  have z := ForwardRuleRelabelling.relabelBranch_fst (translation K V σ π d) ((Over.post K).obj Q) i
  refine (Category.assoc _ _ _).trans ((congrArg (e ≫ ·) z).trans ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (instancesIso K V σ π i).hom) (ruleObjectIso_fst K (R) Q i))

@[reassoc] theorem mappedInput_values (Q : Over (sorts C)) (i : Fin (max d 2+1)) :
    (mappedInputIso K V σ π Q i).hom ≫ pullback.snd _ _ = K.map (pullback.snd _ _) ≫ (powerIso K Q.left i).hom := by
  let e := (ruleObjectIso K (R) Q i).hom
  have z := ForwardRuleRelabelling.relabelBranch_snd (translation K V σ π d) ((Over.post K).obj Q) i
  exact (Category.assoc _ _ _).trans ((congrArg (e ≫ ·) z).trans (ruleObjectIso_snd K (R) Q i))

def mappedAllInputsIso (Q : Over (sorts C)) (d : ℕ) :
    K.obj (((rules V σ π d).inference.obj Q).left) ≅ ((rules v₀ (σ₀) (π₀) d).inference.obj (mappedFamily K Q)).left :=
  FiniteInferenceEvaluation.sumIso K (rules V σ π d) Q ≪≫
    ForwardRuleRelabelling.relabelInputIso (translation K V σ π d) ((Over.post K).obj Q)

@[reassoc] theorem mappedAllInputs_iota (Q : Over (sorts C)) (i : Fin (max d 2+1)) :
    K.map (Sigma.ι ((R).ruleObject Q) i) ≫ (mappedAllInputsIso K V σ π Q d).hom =
      (mappedInputIso K V σ π Q i).hom ≫ Sigma.ι ((S).ruleObject (mappedFamily K Q)) i := by
  change K.map _ ≫ (FiniteInferenceEvaluation.sumIso K (R) Q).hom ≫ (Sigma.mapIso _).hom = _
  rw [FiniteInferenceEvaluation.sumIso_iota_assoc, Sigma.ι_mapIso_hom]
  exact (Category.assoc _ _ _).symm

end CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
