/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneQuotientIdempotents

/-! # The quotient on representatives, diagonal pairs and separators -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.RestrictionCategory CategoryTheory.CoprodStruct
open FailureOfComposition FailureOfComposition.TypedProgramCategory
open CategoricalEssentialIncompleteness.LocalConnectedness
open PCategoryStruct (nearProd)
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.ProgramClasses
variable (T T' : ArithmeticTheory) [𝗣𝗔 ⪯ T] [𝗣𝗔 ⪯ T'] [T ⪯ T']

example (X Y : PrintedObjectCoding.NormalizedCategory T) (e : ℕ) :
    (extension T T').map (arrow T X Y e)=arrow T' X Y e := extension_arrow T T' X Y e

example (X Y : PrintedObjectCoding.NormalizedCategory T) :
    Function.Surjective ((extension T T').map (X:=X) (Y:=Y)) := extension_surjective T T' X Y

example (X : PrintedObjectCoding.NormalizedCategory T) (a b c d : Idem X)
    (h : Complementary c d) (ha : a ≤ c) (hb : b ≤ d) :
    let q := extensionIdempotent T T' (X:=X)
    Complementary (q c) (q d) ∧ q a ≤ q c ∧ q b ≤ q d := image_separator T T' X a b c d h ha hb

example (h : Consistent T') (τ : nearProd (omegaObject T) (omegaObject T) ⟶ omegaObject T)
    (hτ : RecursionCategory.IsTuringMorphism τ) (b : omegaObject T ≅ coprod (omegaObject T) (omegaObject T)) :
    let p := (idempotentOrder T (number T)).symm
    let q := extensionIdempotent T T' (X:=number T)
    LocalConnectedness.Inseparable (q (p (diagonal0 τ b))) (q (p (diagonal1 τ b))) := image_pair_inseparable T T' h τ hτ b

#print axioms extension_comparison
#print axioms extension_arrow
#print axioms extension_surjective
#print axioms extendClass_trans
#print axioms normalizedJoins
#print axioms image_separator
#print axioms diagonal_images
#print axioms image_pair_inseparable

end CategoricalEssentialIncompleteness.V46.KleeneEquational.ProgramClasses
