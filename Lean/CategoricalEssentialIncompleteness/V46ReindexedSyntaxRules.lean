module

public import CategoricalEssentialIncompleteness.V46TwoSortedSyntaxInitiality
public import CategoricalEssentialIncompleteness.V46ReindexedRuleInitiality

/-! # Reindexing the finite rule presentation of syntax

The comparison sends each of the two sort points and each labeled
constructor to its counterpart in the image signature. It compares
every arity, in particular the empty tuple and the two binary
constructors present for every signature bound.
-/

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

def sortsIso : K.obj (sorts C) ≅ sorts D :=
  (asIso (coprodComparison K (⊤_ C) (⊤_ C))).symm ≪≫ coprod.mapIso (asIso (terminalComparison K)) (asIso (terminalComparison K))

@[reassoc] theorem map_point (s : SortName) :
    K.map (point (D := C) s) ≫ (sortsIso K).hom = terminalComparison K ≫ point s := by
  cases s <;> simp [point, sortsIso, map_inl_inv_coprodComparison_assoc, map_inr_inv_coprodComparison_assoc]

@[reassoc] theorem map_sortTuple (s : SortName) (n : ℕ) :
    K.map (sortTuple (D := C) s n) ≫ (powerIso K (sorts C) n).hom ≫ finitePowerMap (sortsIso K).hom n =
      terminalComparison K ≫ sortTuple s n := by
  induction n with
  | zero => exact terminalIsTerminal.hom_ext _ _
  | succ n ih =>
    cases n with
    | zero => simpa [sortTuple, powerIso, finitePowerMap] using map_point K s
    | succ n =>
      change K.map (prod.lift (sortTuple s (n+1)) (point s)) ≫
          (prodComparison K _ _ ≫ prod.map (powerIso K (sorts C) (n+1)).hom (𝟙 _)) ≫
          prod.map (finitePowerMap (sortsIso K).hom (n+1)) (sortsIso K).hom =
        terminalComparison K ≫ prod.lift (sortTuple s (n+1)) (point s)
      apply prod.hom_ext
      · simp only [Category.assoc, prod.map_fst_assoc, prod.map_fst, prodComparison_fst_assoc, ← K.map_comp_assoc, prod.lift_fst, ih]
      · simp only [Category.assoc, prod.map_snd_assoc, prod.map_snd, prodComparison_snd_assoc,
          Category.id_comp, ← K.map_comp_assoc, prod.lift_snd, map_point]

variable (V : C) (σ π : ℕ → C) {d : ℕ}
local notation "v₀" => K.obj V
local notation "σ₀" => fun n => K.obj (σ n)
local notation "π₀" => fun n => K.obj (π n)
local notation "R" => rules V σ π d
local notation "S" => rules v₀ (σ₀) (π₀) d

def coefficientIso : (t : Constructor d) → K.obj (coefficient V σ π t) ≅ coefficient v₀ (σ₀) (π₀) t
  | .variable | .quantification | .function _ | .relation _ => Iso.refl _
  | .equality | .negation | .implication => asIso (terminalComparison K)

def instancesIso (i : Fin (max d 2+1)) : K.obj ((R).instances i) ≅ (S).instances i :=
  (asIso (sigmaComparison K (fun t : AtArity d i => coefficient V σ π t.1))).symm ≪≫
    Sigma.mapIso (fun t : AtArity d i => coefficientIso K V σ π t.1)

@[reassoc] theorem instancesIso_constructor (i : Fin (max d 2+1)) (t : AtArity d i) :
    K.map (includeConstructor V σ π t) ≫ (instancesIso K V σ π i).hom =
      (coefficientIso K V σ π t.1).hom ≫ includeConstructor v₀ (σ₀) (π₀) t := by
  simp [includeConstructor, instancesIso]

def translation (d : ℕ) : (mappedRules K (rules V σ π d)).Translation (rules v₀ (σ₀) (π₀) d) where
  formula := (sortsIso K).hom
  map i := (instancesIso K V σ π i).hom
  premises i := by
    apply FiniteInferenceEvaluation.mapSum_hom_ext K (fun t : AtArity d i => coefficient V σ π t.1)
    intro t
    change K.map (includeConstructor V σ π t) ≫ (instancesIso K V σ π i).hom ≫ (rules v₀ (σ₀) (π₀) d).premises i =
      K.map (includeConstructor V σ π t) ≫ (K.map ((rules V σ π d).premises i) ≫ (powerIso K (sorts C) i).hom) ≫ finitePowerMap (sortsIso K).hom i
    simp only [instancesIso_constructor_assoc, constructor_premises, Category.assoc, ← K.map_comp_assoc,
      K.map_comp, map_sortTuple]
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ sortTuple t.1.input i) (terminalIsTerminal.hom_ext _ _)
  conclusion i := by
    apply FiniteInferenceEvaluation.mapSum_hom_ext K (fun t : AtArity d i => coefficient V σ π t.1)
    intro t
    change K.map (includeConstructor V σ π t) ≫ (instancesIso K V σ π i).hom ≫ (rules v₀ (σ₀) (π₀) d).conclusion i =
      K.map (includeConstructor V σ π t) ≫ K.map ((rules V σ π d).conclusion i) ≫ (sortsIso K).hom
    rw [instancesIso_constructor_assoc, constructor_conclusion, ← K.map_comp_assoc, constructor_conclusion, K.map_comp,
      Category.assoc, map_point, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ point t.1.output) (terminalIsTerminal.hom_ext _ _)

end CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
