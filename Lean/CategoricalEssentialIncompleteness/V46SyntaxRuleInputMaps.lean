module

public import CategoricalEssentialIncompleteness.V46SyntaxRuleConstructorSum

/-! # Naturality of the typed inference inputs in the judgment family -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {Q S : Over (sorts D)} (h : Q ⟶ S)

def fiberMap (b : SortName) : fiber Q b ⟶ fiber S b := ((Over.pullback (point b)).map h).left

@[reassoc] theorem fiberMap_inclusion (b : SortName) :
    fiberMap h b ≫ fiberInclusion S b = fiberInclusion Q b ≫ h.left := by simp [fiberMap, fiberInclusion]

variable (V : D) (σ π : ℕ → D) {d : ℕ}

def monomialMap {n : ℕ} (t : AtArity d n) : monomial V σ π Q t ⟶ monomial V σ π S t :=
  prod.map (𝟙 _) (finitePowerMap (fiberMap h t.1.input) n)

theorem inputConstructor_map (i : Fin (max d 2+1)) (t : AtArity d i) :
    inputConstructor V σ π Q i t ≫ (rules V σ π d).ruleMap h i =
      monomialMap h V σ π t ≫ inputConstructor V σ π S i t := by
  apply pullback.hom_ext
  · rw [Category.assoc, RulePresentation.ruleMap_fst, inputConstructor_fst, Category.assoc, inputConstructor_fst]
    simp [monomialMap]
  · rw [Category.assoc, RulePresentation.ruleMap_snd, ← Category.assoc, inputConstructor_snd,
      Category.assoc, inputConstructor_snd, inputValues, inputValues, Category.assoc]
    simp only [monomialMap, prod.map_snd_assoc]
    exact congrArg (prod.snd ≫ ·) ((finitePowerMap_comp _ _ i).symm.trans
      ((congrArg (fun k => finitePowerMap k i) (fiberMap_inclusion h t.1.input).symm).trans (finitePowerMap_comp _ _ i)))

def constructorMap (t : Constructor d) : inputMonomial V σ π Q t ⟶ inputMonomial V σ π S t :=
  monomialMap h V σ π t.inArity

@[reassoc] theorem ruleConstructor_map (t : Constructor d) :
    ruleConstructor V σ π Q t ≫ ((rules V σ π d).inference.map h).left =
      constructorMap h V σ π t ≫ ruleConstructor V σ π S t := by
  change (inputConstructor V σ π Q t.index t.inArity ≫ Sigma.ι _ _) ≫ Limits.Sigma.map _ = _
  rw [Category.assoc, Sigma.ι_map, ← Category.assoc, inputConstructor_map, Category.assoc]
  rfl

end CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
