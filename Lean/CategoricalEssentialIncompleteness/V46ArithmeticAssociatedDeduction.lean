/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module
public import CategoricalEssentialIncompleteness.V46ArithmeticSignedTheory
public import CategoricalEssentialIncompleteness.V46SyntacticSliceDerivations
public import CategoricalEssentialIncompleteness.V46GeneralizedReflexivity
public import CategoricalEssentialIncompleteness.V46SliceClosedTheories

/-! # Parameterized deduction and a common logical point for the arithmetic theory -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open CategoryTheory CategoryTheory.Limits
open CategoricalEssentialIncompleteness.V46.SyntacticPredicates

namespace CategoricalEssentialIncompleteness.V46.ArithmeticAssociatedDeduction
local notation "F₀" => ArithmeticSignedTheory.presentation
local notation "N" => (PrintedObjectCoding.Number : PredicateCategory 𝗣𝗔)
local notation "S" => NullaryPresentations.syntaxData (F₀) N
local notation "G" => SyntacticPredicates.realization 𝗣𝗔

local instance (P : TotalSplit 𝗣𝗔) : Regular (Over P) := RegularSlices.regular P
local instance (P : TotalSplit 𝗣𝗔) : PreservesFiniteLimits (constantFamilyFunctor P) :=
  SliceBaseChangeGeometry.constant_preservesFiniteLimits P

/-- Only axiom subobjects of the constant sentence family are indexed.
Their coefficients may depend on the parameter in an arbitrary way. -/
def rules (P : TotalSplit 𝗣𝗔)
    (A : Subobject ((constantFamilyFunctor P).obj ((G).obj (S).sentenceObject))) :=
  firstOrderRules ((constantFamilyFunctor P).map ((G).map (S).logicalAxioms))
    ((constantFamilyFunctor P).map ((G).map (S).sentenceInclusion)) A.arrow
    (FirstOrderRuleTransport.mappedAll (constantFamilyFunctor P)
      (FirstOrderRuleTransport.mappedAll (G) (S).quantifierConstructor))
    (FirstOrderRuleTransport.mappedImp (constantFamilyFunctor P)
      (FirstOrderRuleTransport.mappedImp (G) (S).implicationConstructor))

def proofs (P : TotalSplit 𝗣𝗔)
    (A : Subobject ((constantFamilyFunctor P).obj ((G).obj (S).sentenceObject))) :
    Endofunctor.Algebra (rules P A).inference :=
  SyntacticSliceDerivations.algebra 𝗣𝗔 (rules P A)

def initial (P : TotalSplit 𝗣𝗔)
    (A : Subobject ((constantFamilyFunctor P).obj ((G).obj (S).sentenceObject))) :
    IsInitial (proofs P A) := SyntacticSliceDerivations.initial 𝗣𝗔 (rules P A)

def pointDomain : TotalSplit 𝗣𝗔 := (G).obj terminalCarrier

def pointDomain_terminal : IsTerminal pointDomain :=
  IsTerminal.isTerminalObj (G) _ (SyntacticPredicates.terminalIsTerminal 𝗣𝗔)

/-- The variable with code zero in the original signed language. -/
def variableZero := ArithmeticSignedAtoms.numberInclusion terminalCarrier

theorem variableZero_value (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (p : SyntacticLists.Obj 𝗣𝗔 M terminalCarrier) :
    ((SyntacticLists.F 𝗣𝗔 M).map variableZero p).val = 0 :=
  (ArithmeticSignedAtoms.numberInclusion_value M terminalCarrier p).trans ((terminalCarrier_eval p.val).mp p.property)

/-- The sentence obtained by generalizing the reflexivity axiom at variable zero. -/
def theoremPoint : pointDomain ⟶ (G).obj (S).sentenceObject :=
  (G).map (GeneralizedReflexivity.sentence (S) variableZero)

def logicalPoint : pointDomain ⟶ (G).obj (S).logicalParameters :=
  (G).map (GeneralizedReflexivity.instanceLabel (S) variableZero)

theorem logicalPoint_diagram : logicalPoint ≫ (G).map (S).logicalAxioms =
    (G).map (GeneralizedReflexivity.body (S) variableZero) := by
  rw [logicalPoint, ← Functor.map_comp, GeneralizedReflexivity.instanceLabel_formula]

theorem generalization_diagram :
    prod.lift ((G).map variableZero) (logicalPoint ≫ (G).map (S).logicalAxioms) ≫
      FirstOrderRuleTransport.mappedAll (G) (S).quantifierConstructor =
        theoremPoint ≫ (G).map (S).sentenceInclusion := by
  rw [logicalPoint_diagram, theoremPoint, ← Functor.map_comp, GeneralizedReflexivity.sentence_inclusion]
  let t := GeneralizedReflexivity.body (S) variableZero
  have h : (G).map (prod.lift variableZero t) ≫ prodComparison (G) N (S).algebra.a.2 =
      prod.lift ((G).map variableZero) ((G).map t) := by
    apply prod.hom_ext
    · simp only [Category.assoc, prodComparison_fst, ← Functor.map_comp, prod.lift_fst]
    · simp only [Category.assoc, prodComparison_snd, ← Functor.map_comp, prod.lift_snd]
  change prod.lift ((G).map variableZero) ((G).map t) ≫
      inv (prodComparison (G) N (S).algebra.a.2) ≫ (G).map (S).quantifierConstructor =
    (G).map (prod.lift variableZero t ≫ (S).quantifierConstructor)
  rw [← h, Category.assoc, IsIso.hom_inv_id_assoc, Functor.map_comp]

/-- Every closed theory contains the same universally quantified equality. -/
theorem point_factors (U : FirstOrderReflection.Theory (ArithmeticSignedTotal.proofs (F₀))) :
    ∃ point : pointDomain ⟶ (U.val : TotalSplit 𝗣𝗔), point ≫ U.val.arrow = theoremPoint :=
  GeneralizedReflexivity.factors ((G).map (S).logicalAxioms) ((G).map (S).sentenceInclusion)
    (FirstOrderRuleTransport.mappedAll (G) (S).quantifierConstructor)
    (FirstOrderRuleTransport.mappedImp (G) (S).implicationConstructor)
    (ArithmeticSignedTotal.proofs (F₀)) ((G).map variableZero) logicalPoint theoremPoint
    generalization_diagram U

/-- The theorem point in the original signed theory. -/
def signedPoint : pointDomain ⟶ ((ArithmeticSignedTotal.theory (F₀)).val : TotalSplit 𝗣𝗔) :=
  (point_factors (ArithmeticSignedTotal.theory (F₀))).choose

theorem signedPoint_over : signedPoint ≫ (ArithmeticSignedTotal.theory (F₀)).val.arrow = theoremPoint :=
  (point_factors (ArithmeticSignedTotal.theory (F₀))).choose_spec

/-- The extension point is the composite of the original point with its inclusion. -/
theorem extensionPoint_over (U : FirstOrderReflection.Theory (ArithmeticSignedTotal.proofs (F₀)))
    (h : (ArithmeticSignedTotal.theory (F₀)).val ≤ U.val) :
    (signedPoint ≫ Subobject.ofLE _ _ h) ≫ U.val.arrow = theoremPoint := by
  rw [Category.assoc, Subobject.ofLE_arrow, signedPoint_over]

end CategoricalEssentialIncompleteness.V46.ArithmeticAssociatedDeduction
