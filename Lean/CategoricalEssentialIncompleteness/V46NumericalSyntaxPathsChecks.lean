/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46NumericalSyntaxPaths

/-! # Literal numerical coordinates in the word and path comparison of Proposition 8.8 -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace CategoricalEssentialIncompleteness.V46.NumericalNamed.SortPaths
open SyntacticPredicates SyntaxLabelRecords StackEdges NumericalCoordinates
variable (V : NumericalTuples.Object) (σ π : ℕ → NumericalTuples.Object) (d : ℕ) (sort : Bool)
local notation "V₀" => codedPredicate V
local notation "σ₀" => (fun n => codedPredicate (σ n))
local notation "π₀" => (fun n => codedPredicate (π n))

example (z : NumericalTuples.Point (predicateObject (printedCarrier d V₀ σ₀ π₀ sort))) :
    ((codeIso V σ π d sort).hom.toFun z).val = recordPrinted d V₀ σ₀ π₀ (M := ℕ) z.val :=
  record_value V σ π d sort z

example (p : NumericalTuples.Point (predicateObject (pathCarrier d V₀ σ₀ π₀ sort))) :
    ((codeIso V σ π d sort).inv.toFun p).val = readPrinted d (M := ℕ) p.val :=
  read_value V σ π d sort p

example (P : NumericalTuples.Object) :
    IsInitial (SyntaxPolynomial.algebraWithParameters (SyntaxPolynomial.termExpression V σ d)
      (SyntaxPolynomial.formulaExpression V π d) (algebra V σ π d) P) := initialOver V σ π d P

#print axioms codeIso
#print axioms record_value
#print axioms read_value
#print axioms algebraIso
#print axioms initialOver
end CategoricalEssentialIncompleteness.V46.NumericalNamed.SortPaths
