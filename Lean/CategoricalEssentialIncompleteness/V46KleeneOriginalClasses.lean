/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneOriginalTrace
public import CategoricalEssentialIncompleteness.V46KleenePointwiseComposition
public import CategoricalEssentialIncompleteness.V46KleeneQuotientIdempotents

/-! # Uniform equality of indices for the trace formula of Section 6

For each pair of objects in the normalized program category, the class of
an equational program index represents the morphism with that index.
Extension of the arithmetic theory preserves the chosen representative.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment CategoryTheory
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.OriginalTrace
open PrintedObjectCoding FailureOfComposition.UniformIndexQuotient

abbrev sectionGraph (e : ℕ) : Graph := KleeneComputation.programSection graph e

theorem section_eval (e : ℕ) {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x y : M) :
    (sectionGraph e).val.Evalb ![x,y] ↔ computationGraph.val.Evalb ![(e:M),x,y] := by
  simpa [sectionGraph,KleeneComputation.programSection,numeral_eq_natCast_app] using graph_at (e:M) x y

variable (T : ArithmeticTheory) [𝗣𝗔 ⪯ T]

theorem section_comparison (e : ℕ) : Uniform T (sectionGraph e) (ProgramClasses.nativeGraph e) :=
  WeakerThan.pbl (𝓢 := 𝗣𝗔) (ChosenTrace.section_uniform graph agreement_PA e)

def uniformSetoid : Setoid ℕ where
  r e f := Uniform T (sectionGraph e) (sectionGraph f)
  iseqv := ⟨fun e => uniform_refl T (sectionGraph e),fun h => uniform_symm h,fun h k => uniform_trans h k⟩

theorem uniform_iff (e f : ℕ) : Uniform T (sectionGraph e) (sectionGraph f) ↔
    Uniform T (ProgramClasses.nativeGraph e) (ProgramClasses.nativeGraph f) :=
  ⟨fun h => uniform_trans (uniform_symm (section_comparison T e)) (uniform_trans h (section_comparison T f)),
   fun h => uniform_trans (section_comparison T e) (uniform_trans h (uniform_symm (section_comparison T f)))⟩

def classEquiv : Quotient (uniformSetoid T) ≃ ProgramClasses.NativeQuotient T :=
  Quotient.congrRight (uniform_iff T)

theorem class_mk (e : ℕ) : classEquiv T (Quotient.mk _ e)=ProgramClasses.nativeClass T e := rfl

def homEquiv (X Y : NormalizedCategory T) : Quotient (uniformSetoid T) ≃ (X ⟶ Y) :=
  (classEquiv T).trans (ProgramClasses.homEquiv T X Y).symm

theorem hom_mk (X Y : NormalizedCategory T) (e : ℕ) :
    homEquiv T X Y (Quotient.mk _ e)=ProgramClasses.arrow T X Y e := rfl

theorem hom_comp (X Y Z : NormalizedCategory T) (e f : ℕ) :
    homEquiv T X Y (Quotient.mk _ e) ≫ homEquiv T Y Z (Quotient.mk _ f) =
      homEquiv T X Z (Quotient.mk _ (PrintedEvaluation.compose f e)) :=
  ProgramClasses.printed_comp T X Y Z e f

theorem hom_id (X : NormalizedCategory T) :
    homEquiv T X X (Quotient.mk _ IdentitySystem.identityIndex)=𝟙 X :=
  (hom_mk T X X IdentitySystem.identityIndex).trans (ProgramClasses.printed_id T X)

theorem arrow_equality (X Y : NormalizedCategory T) (e f : ℕ) :
    ProgramClasses.arrow T X Y e=ProgramClasses.arrow T X Y f ↔ Uniform T (sectionGraph e) (sectionGraph f) :=
  (ProgramClasses.arrow_eq T X Y e f).trans (uniform_iff T e f).symm

variable (T' : ArithmeticTheory) [𝗣𝗔 ⪯ T'] [T ⪯ T']

def extend : Quotient (uniformSetoid T) → Quotient (uniformSetoid T') :=
  Quotient.map id (fun _ _ h => WeakerThan.pbl (𝓢 := T) (𝓣 := T') h)

theorem extension_mk (e : ℕ) :
    extend T T' (Quotient.mk (uniformSetoid T) e)=Quotient.mk (uniformSetoid T') e := rfl

theorem extension_hom (X Y : NormalizedCategory T) (c : Quotient (uniformSetoid T)) :
    homEquiv T' X Y (extend T T' c)=(ProgramClasses.extension T T').map (homEquiv T X Y c) := by
  induction c using Quotient.inductionOn with
  | _ e => exact (ProgramClasses.extension_arrow T T' X Y e).symm

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.OriginalTrace
