/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46SyntaxPathAlgebra
public import CategoricalEssentialIncompleteness.V46NumericalNamedLiteralPresentation
public import CategoricalEssentialIncompleteness.V46NumericalArithmeticGraphsFunctor

/-! # The exponential constructor words and numerical sort-stack paths of Proposition 8.8 -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace CategoricalEssentialIncompleteness.V46.NumericalNamed.SortPaths
open SyntacticPredicates SyntacticSyntax SyntaxLabelRecords SyntaxLabelRecords.StackEdges
open NumericalCoordinates NumericalArithmetic
variable (V : NumericalTuples.Object) (σ π : ℕ → NumericalTuples.Object) (d : ℕ) (sort : Bool)
local notation "V₀" => codedPredicate V
local notation "σ₀" => (fun n => codedPredicate (σ n))
local notation "π₀" => (fun n => codedPredicate (π n))
local notation "W" => printedCarrier d V₀ σ₀ π₀ sort
local notation "Pth" => pathCarrier d V₀ σ₀ π₀ sort

def codeIso : predicateObject W ≅ predicateObject Pth :=
  numericalInterpretation.mapIso (pathIso d V₀ σ₀ π₀ sort 𝗣𝗔)

theorem record_value (x : NumericalTuples.Point (predicateObject W)) :
    ((codeIso V σ π d sort).hom.toFun x).val = recordPrinted d V₀ σ₀ π₀ (M := ℕ) x.val := by
  exact (congrArg Subtype.val (numericalInterpretation_value (pathIso d V₀ σ₀ π₀ sort 𝗣𝗔).hom x)).trans
    (pathMorphism_value d V₀ σ₀ π₀ sort 𝗣𝗔 ℕ x)

theorem read_value (p : NumericalTuples.Point (predicateObject Pth)) :
    ((codeIso V σ π d sort).inv.toFun p).val = readPrinted d (M := ℕ) p.val := by
  let x := (codeIso V σ π d sort).inv.toFun p
  have he : (codeIso V σ π d sort).hom.toFun x = p := by
    have ht := congrArg (fun f => NumericalTuples.Map.toFun f p) (codeIso V σ π d sort).inv_hom_id
    exact ht
  have hz := (record_value V σ π d sort x).symm.trans (congrArg Subtype.val he)
  exact (read_recordPrinted d V₀ σ₀ π₀ sort (M := ℕ) x.val x.property).symm.trans
    (congrArg (readPrinted d (M := ℕ)) hz)

def fromPlain : predicateObject (Postfix.plainCarrier sort (termShape V₀ σ₀ d) (formulaShape V₀ π₀ d)) ≅
    predicateObject Pth :=
  numericalInterpretation.mapIso ((Postfix.plainCarrierIso 𝗣𝗔 sort _ _).symm ≪≫ wordIso d V₀ σ₀ π₀ sort 𝗣𝗔)
    ≪≫ codeIso V σ π d sort

local notation "K₁" => SyntaxPolynomial.termExpression V σ d
local notation "K₂" => SyntaxPolynomial.formulaExpression V π d

def pairIso : (literalWordAlgebra V σ π d).a ≅
    (predicateObject (pathCarrier d V₀ σ₀ π₀ false), predicateObject (pathCarrier d V₀ σ₀ π₀ true)) where
  hom := ((fromPlain V σ π d false).hom, (fromPlain V σ π d true).hom)
  inv := ((fromPlain V σ π d false).inv, (fromPlain V σ π d true).inv)
  hom_inv_id := Prod.ext (fromPlain V σ π d false).hom_inv_id (fromPlain V σ π d true).hom_inv_id
  inv_hom_id := Prod.ext (fromPlain V σ π d false).inv_hom_id (fromPlain V σ π d true).inv_hom_id

def algebra : Endofunctor.Algebra (SyntaxPolynomial.jointFunctor K₁ K₂) :=
  algebraOnIso _ (literalWordAlgebra V σ π d) (pairIso V σ π d)

def algebraIso : literalWordAlgebra V σ π d ≅ algebra V σ π d :=
  algebraOnIsoComparison _ _ (pairIso V σ π d)

def initialOver (P : NumericalTuples.Object) : IsInitial
    (SyntaxPolynomial.algebraWithParameters K₁ K₂ (algebra V σ π d) P) :=
  (literalWordParameterInitial V σ π d P).ofIso (parameterAlgebraIso K₁ K₂ P (algebraIso V σ π d))

end CategoricalEssentialIncompleteness.V46.NumericalNamed.SortPaths
