/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46SyntaxPathComposition

/-! # Ordered constructors on the sort-stack paths of Proposition 6.5 -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords.StackEdges
open SyntacticPredicates SyntacticSyntax SyntacticSyntax.Coding SyntacticSyntax.Postfix Constructor
variable (T : ArithmeticTheory) [𝗣𝗔 ⪯ T]
variable (V : PredicateCategory T) (σ π : ℕ → PredicateCategory T) (d : ℕ)
local notation "A" => termShape V σ d
local notation "B" => formulaShape V π d
local notation "termPoly" => SyntaxPolynomial.termExpression (D := PredicateCategory T) V σ d
local notation "formulaPoly" => SyntaxPolynomial.formulaExpression (D := PredicateCategory T) V π d
local notation "jointPoly" => SyntaxPolynomial.jointFunctor termPoly formulaPoly

def pathsIso : Iso (C := PredicateCategory T × PredicateCategory T)
    (SyntaxLabelRecords.algebra T V σ π d).a
    (pathCarrier d V σ π false, pathCarrier d V σ π true) where
  hom := ((pathIso d V σ π false T).hom, (pathIso d V σ π true T).hom)
  inv := ((pathIso d V σ π false T).inv, (pathIso d V σ π true T).inv)
  hom_inv_id := Prod.ext (pathIso d V σ π false T).hom_inv_id (pathIso d V σ π true T).hom_inv_id
  inv_hom_id := Prod.ext (pathIso d V σ π false T).inv_hom_id (pathIso d V σ π true T).inv_hom_id

local notation "pathPair" => pathsIso T V σ π d

/-- Read the argument paths in order, append the constructor, and record the resulting path. -/
def pathAlgebra : Endofunctor.Algebra jointPoly where
  a := (pathCarrier d V σ π false, pathCarrier d V σ π true)
  str := (jointPoly).map (pathPair).inv ≫ (SyntaxLabelRecords.algebra T V σ π d).str ≫ (pathPair).hom

def algebraPathIso : SyntaxLabelRecords.algebra T V σ π d ≅ pathAlgebra T V σ π d := by
  refine Endofunctor.Algebra.isoMk (pathPair) ?_
  change (jointPoly).map (pathPair).hom ≫ ((jointPoly).map (pathPair).inv ≫
    (SyntaxLabelRecords.algebra T V σ π d).str ≫ (pathPair).hom) = _
  rw [← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, (jointPoly).map_id, Category.id_comp]

def parameterPathIso (P : PredicateCategory T) :
    SyntaxPolynomial.algebraWithParameters termPoly formulaPoly (SyntaxLabelRecords.algebra T V σ π d) P ≅
    SyntaxPolynomial.algebraWithParameters termPoly formulaPoly (pathAlgebra T V σ π d) P :=
  parameterAlgebraIso termPoly formulaPoly P (algebraPathIso T V σ π d)

def pathsInitial : IsInitial (pathAlgebra T V σ π d) :=
  (SyntaxLabelRecords.initial T V σ π d).ofIso (algebraPathIso T V σ π d)

def pathsInitialOver (P : PredicateCategory T) :
    IsInitial (SyntaxPolynomial.algebraWithParameters termPoly formulaPoly (pathAlgebra T V σ π d) P) :=
  (SyntaxLabelRecords.initialOver T V σ π d P).ofIso (parameterPathIso T V σ π d P)

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

omit [𝗣𝗔 ⪯ T] in
/-- The last edge carries the original constructor, symbol and lower stack.
The preceding argument path is empty for a nullary constructor. -/
theorem record_constructor (c : Constructor d) (l w : M) :
    recordPrinted d V σ π (ExponentialLists.append w (ExponentialLists.cons (c.record l) 0)) =
      concat (recordPrinted d V σ π w)
        ⟪c.polynomialRecord l,
          lowerAt A B (concat (toPolynomialWord d w) (c.polynomialRecord l)) (len (toPolynomialWord d w))⟫ := by
  rw [recordPrinted, to_snoc, decorate_snoc]
  rfl

omit [𝗣𝗔 ⪯ T] in
theorem record_arguments (u v middle : M)
    (hu : run A B (toPolynomialWord d u) 1 = middle+1)
    (hv : run A B (toPolynomialWord d v) 1 ≠ 0) :
    recordPrinted d V σ π (ExponentialLists.append u v) =
      Words.append (recordPrinted d V σ π u) (frameEdges (recordPrinted d V σ π v) (sorts middle)) := by
  simpa only [recordPrinted, to_append] using
    decorate_append A B (toPolynomialWord d u) (toPolynomialWord d v) middle hu hv

end CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords.StackEdges
