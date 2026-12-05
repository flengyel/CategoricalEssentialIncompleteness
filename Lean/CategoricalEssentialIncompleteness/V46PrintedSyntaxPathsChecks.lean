/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46SyntaxPathAlgebra

/-! # The printed path and word equations of Proposition 6.5 -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords.StackEdges
open SyntacticPredicates SyntacticSyntax SyntacticSyntax.Coding SyntacticSyntax.Postfix
variable (T : ArithmeticTheory) [𝗣𝗔 ⪯ T] (V : PredicateCategory T) (σ π : ℕ → PredicateCategory T)
variable (d : ℕ) (sort : Bool)
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

example (a b : RawPolynomial) (p i : M) (hp : Composable a b p) (hi : i ≤ len p) :
    statusSort (runPrefix a b (labels p) i 1) = before p i + 1 := read_prefix a b p hp i hi

example : Primrec (recordPrinted d V σ π (M := ℕ)) := recordPrinted_primrec d V σ π
example : Primrec (readPrinted d (M := ℕ)) := readPrinted_primrec d

example (p : M) (hp : PathOfSort d V σ π sort p) :
    recordPrinted d V σ π (readPrinted d p) = p := record_readPrinted d V σ π sort p hp

example (z : M) (hz : (printedCarrier d V σ π sort).val.Evalb ![z]) :
    readPrinted d (recordPrinted d V σ π z) = z := read_recordPrinted d V σ π sort z hz

example : Iso (C := PredicateCategory T) (printedCarrier d V σ π sort) (pathCarrier d V σ π sort) :=
  pathIso d V σ π sort T

local notation "K₁" => SyntaxPolynomial.termExpression (D := PredicateCategory T) V σ d
local notation "K₂" => SyntaxPolynomial.formulaExpression (D := PredicateCategory T) V π d

example (P : PredicateCategory T) :
    SyntaxPolynomial.algebraWithParameters K₁ K₂ (SyntaxLabelRecords.algebra T V σ π d) P ≅
    SyntaxPolynomial.algebraWithParameters K₁ K₂ (pathAlgebra T V σ π d) P := parameterPathIso T V σ π d P

example (P : PredicateCategory T) :
    IsInitial (SyntaxPolynomial.algebraWithParameters K₁ K₂ (pathAlgebra T V σ π d) P) :=
  pathsInitialOver T V σ π d P

#print axioms read_prefix
#print axioms recordPrinted_primrec
#print axioms readPrinted_primrec
#print axioms read_recordPrinted
#print axioms record_readPrinted
#print axioms pathCarrier_eval
#print axioms pathIso
#print axioms decorate_append
#print axioms record_constructor
#print axioms record_arguments
#print axioms algebraPathIso
#print axioms parameterPathIso
#print axioms pathsInitialOver

end CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords.StackEdges
