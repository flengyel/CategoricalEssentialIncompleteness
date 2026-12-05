/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46SyntaxWordComparison
public import CategoricalEssentialIncompleteness.V46SyntaxConstructorWords
public import CategoricalEssentialIncompleteness.V46SyntacticSyntaxPlain

/-! # The initial syntax algebra on the printed record words -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords
open SyntacticPredicates SyntacticSyntax SyntacticSyntax.Coding Constructor

variable (T : ArithmeticTheory) [𝗣𝗔 ⪯ T]
variable (V : PredicateCategory T) (σ π : ℕ → PredicateCategory T) (d : ℕ)
local notation "termPoly" => SyntaxPolynomial.termExpression (D := PredicateCategory T) V σ d
local notation "formulaPoly" => SyntaxPolynomial.formulaExpression (D := PredicateCategory T) V π d
local notation "jointPoly" => SyntaxPolynomial.jointFunctor termPoly formulaPoly
local notation "X" => printedCarrier d V σ π false
local notation "Y" => printedCarrier d V σ π true

def pairIso : Iso (C := PredicateCategory T × PredicateCategory T) (postfixAlgebra T termPoly formulaPoly).a (X,Y) where
  hom := ((wordIso d V σ π false T).hom,(wordIso d V σ π true T).hom)
  inv := ((wordIso d V σ π false T).inv,(wordIso d V σ π true T).inv)
  hom_inv_id := Prod.ext (wordIso d V σ π false T).hom_inv_id (wordIso d V σ π true T).hom_inv_id
  inv_hom_id := Prod.ext (wordIso d V σ π false T).inv_hom_id (wordIso d V σ π true T).inv_hom_id

local notation "wordPair" => pairIso T V σ π d

def algebra : Endofunctor.Algebra jointPoly where
  a := (X,Y)
  str := (jointPoly).map (wordPair).inv ≫ (postfixAlgebra T termPoly formulaPoly).str ≫ (wordPair).hom

def algebraIso : postfixAlgebra T termPoly formulaPoly ≅ algebra T V σ π d := by
  refine Endofunctor.Algebra.isoMk (wordPair) ?_
  change (jointPoly).map (wordPair).hom ≫ ((jointPoly).map (wordPair).inv ≫ (postfixAlgebra T termPoly formulaPoly).str ≫ (wordPair).hom) = _
  rw [← Category.assoc,← Functor.map_comp,Iso.hom_inv_id,(jointPoly).map_id,Category.id_comp]

def initial : IsInitial (algebra T V σ π d) :=
  (postfixInitial T termPoly formulaPoly).ofIso (algebraIso T V σ π d)

def initialOver (P : PredicateCategory T) :
    IsInitial (SyntaxPolynomial.algebraWithParameters termPoly formulaPoly (algebra T V σ π d) P) :=
  (withParametersInitial T P termPoly formulaPoly).ofIso (parameterAlgebraIso termPoly formulaPoly P (algebraIso T V σ π d))

def syntaxOfWords : CategoricalSyntax (D := PredicateCategory T) V σ π d where
  decidableVariables := SyntacticDecidableVariables.decidableVariables T V
  algebra := algebra T V σ π d
  initial := initial T V σ π d
  stable := initialOver T V σ π d
  lists := ExponentialLists.stableListAlgebra T V

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

omit [𝗣𝗔 ⪯ T] in
/-- On numerical inputs each constructor appends its own record after every
ordered argument word; a nullary constructor appends to the empty word. -/
theorem printed_constructor (c : Constructor d) (l : M) (w : Fin c.arity → M) :
    fromPolynomialWord d (constructor c.hasFormulaSort (if c.hasFormulaSort then formulaShape V π d else termShape V σ d)
      (rootInput c l w)) = ExponentialLists.append (fromPolynomialWord d (argumentWords c.arity w))
        (ExponentialLists.cons (c.record l) 0) := by
  rw [constructor_word,from_snoc]

end CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords
