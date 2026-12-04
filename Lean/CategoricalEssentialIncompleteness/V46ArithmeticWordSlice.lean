/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ArithmeticWordDerivationFamily
public import CategoricalEssentialIncompleteness.V46ReindexedRuleInitiality
public import CategoricalEssentialIncompleteness.V46SliceInference

/-! # The indexed arithmetic rules in the parameter slice

The parameter equations in Proposition 8.5 put each label and each ordered
premise over the common parameter. Forgetting this coordinate recovers the
original rule presentation. Pullback preserves the resulting initial
algebra for every morphism into the parameter object. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

namespace CategoricalEssentialIncompleteness.V46.ArithmeticWordSlice
open ArithmeticIndexedFibers
universe u v
section Parameters
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D] {E F : D}
local instance : Regular (Over E) := RegularSlices.regular E
variable (R : RulePresentation (E ⨯ F) 2) (h : ParameterPreserving R)

abbrev judgments (E F : D) : Over E := Over.mk (prod.fst : E ⨯ F ⟶ E)
abbrev label (i : Fin 3) : Over E := Over.mk (R.conclusion i ≫ prod.fst)

def firstPremise : label R 2 ⟶ judgments E F :=
  Over.homMk (R.premises 2 ≫ prod.fst) (by
    change (R.premises 2 ≫ prod.fst) ≫ prod.fst = R.conclusion 2 ≫ prod.fst
    rw [Category.assoc, h.binary_first])

def secondPremise : label R 2 ⟶ judgments E F :=
  Over.homMk (R.premises 2 ≫ prod.snd) (by
    change (R.premises 2 ≫ prod.snd) ≫ prod.fst = R.conclusion 2 ≫ prod.fst
    rw [Category.assoc, h.binary_second])

def overRules : RulePresentation (judgments E F) 2 where
  instances := label R
  premises := Fin.cases (terminal.from _)
    (Fin.cases (Over.homMk (R.premises 1) h.unary)
      (Fin.cases (prod.lift (firstPremise R h) (secondPremise R h)) (fun i => Fin.elim0 i)))
  conclusion i := Over.homMk (R.conclusion i) rfl

omit [FinitaryExtensive D] in
theorem underlying_rules : SliceRuleObjects.rules (overRules R h) = R := by
  apply congrArg (fun f : ∀ i, R.instances i ⟶ finitePower (E ⨯ F) i.val =>
    RulePresentation.mk R.instances f R.conclusion)
  funext i
  fin_cases i
  · exact terminal.hom_ext _ _
  · exact Category.comp_id _
  · let f := firstPremise R h
    let g := secondPremise R h
    change (prod.lift f g).left ≫ SliceFinitePowers.comparison (judgments E F) 2 = R.premises 2
    apply prod.hom_ext
    · simp only [SliceFinitePowers.comparison,Category.comp_id,Category.assoc,prod.lift_fst]
      exact congrArg Over.Hom.left (prod.lift_fst f g)
    · simp only [SliceFinitePowers.comparison,Category.comp_id,Category.assoc,prod.lift_snd]
      exact congrArg Over.Hom.left (prod.lift_snd f g)

def convert {X : D} {R₁ R₂ : RulePresentation X 2} (eq : R₁ = R₂)
    (B : Endofunctor.Algebra R₁.inference) : Endofunctor.Algebra R₂.inference := eq ▸ B

def convertedInitial {X : D} {R₁ R₂ : RulePresentation X 2} (eq : R₁ = R₂)
    (B : Endofunctor.Algebra R₁.inference) (hi : IsInitial B) : IsInitial (convert eq B) := by
  cases eq
  exact hi

def inSlice (B : Endofunctor.Algebra R.inference) : Endofunctor.Algebra (overRules R h).inference :=
  SliceInference.algebra (overRules R h) (convert (underlying_rules R h).symm B)

def initialInSlice (B : Endofunctor.Algebra R.inference) (hi : IsInitial B) : IsInitial (inSlice R h B) :=
  SliceInference.initial (overRules R h) _ (convertedInitial (underlying_rules R h).symm B hi)
end Parameters

open SyntacticPredicates ArithmeticWordDerivationFamily
local notation "E" => ArithmeticIndexedAxioms.parameter
variable (G : 𝚺₁.Semisentence 3)
local instance (P : TotalSplit 𝗣𝗔) : Regular (Over P) := RegularSlices.regular P
local instance (P : TotalSplit 𝗣𝗔) : FinitaryExtensive (Over P) := RegularSlices.finitaryExtensive P
attribute [local instance] SequentialReindexing.pullbackPreservesFiniteCoproducts

theorem parameterEquations : ParameterPreserving (rules G) :=
  familyParameterPreserving (E) logical sentenceInclusion (ArithmeticWordAxiomFibers.axiomArrow G) generalization implication

def stableInitial {P : TotalSplit 𝗣𝗔} (k : P ⟶ (E)) :
    IsInitial (FiniteInferenceEvaluation.algebra (Over.pullback k) (overRules (rules G) (parameterEquations G))
      (inSlice (rules G) (parameterEquations G) (algebra G))) :=
  RuleStackBaseChange.pullbackInitial (SyntacticLists.totalStableListAlgebra 𝗣𝗔) k _ _
    (initialInSlice (rules G) (parameterEquations G) (algebra G) (initial G))

end CategoricalEssentialIncompleteness.V46.ArithmeticWordSlice
