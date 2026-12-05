/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleenePrintedSentenceMorphism

/-! # Equational program classes and the split sentence morphism -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic CategoryTheory
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational
open PrimeCoordinates ProgramClasses
variable (T : ArithmeticTheory) [𝗣𝗔 ⪯ T]

example (X Y : PrintedObjectCoding.NormalizedCategory T) : (X ⟶ Y) ≃ NativeQuotient T := homEquiv T X Y

example (X Y Z : PrintedObjectCoding.NormalizedCategory T) (e f : ℕ) :
    arrow T X Y e ≫ arrow T Y Z f=arrow T X Z (PrintedEvaluation.compose f e) :=
  printed_comp T X Y Z e f

example (X : PrintedObjectCoding.NormalizedCategory T) :
    arrow T X X IdentitySystem.identityIndex=𝟙 X := printed_id T X

example : SyntacticPredicates.TotalSplit T ≌ PrintedSentenceMorphism.PrintedTotalSplit T :=
  PrintedSentenceMorphism.totalEquivalence T

#print axioms programEquiv
#print axioms homEquiv
#print axioms arrow_relation
#print axioms printed_comp
#print axioms printed_id
#print axioms PrintedSentenceMorphism.totalEquivalence
#print axioms PrintedSentenceMorphism.independent_sentences

end CategoricalEssentialIncompleteness.V46.KleeneEquational
