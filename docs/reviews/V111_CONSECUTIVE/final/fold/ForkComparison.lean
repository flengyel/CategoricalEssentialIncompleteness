module

public import CategoricalEssentialIncompleteness.V46ForkCategoricalSyntax
public import CategoricalEssentialIncompleteness.V46NullarySyntaxAlgebraHom
public import CategoricalEssentialIncompleteness.V46NullarySyntaxParameterConstructors

/-! # The term and equality components in Proposition 10.7 -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits
open CategoricalEssentialIncompleteness.V46
open ForkFirstOrderFormula NullarySyntaxAlgebra

namespace ForkFoldCheck

def ConstructorEquations {E : Type*} [Category* E] [HasFiniteLimits E]
    [HasFiniteCoproducts E] {Ø V X : E} {A B : AlgebraWithEmpty Ø V X} (h : A ⟶ B) : Prop :=
    variableConstructor A ≫ h.f.1 = variableConstructor B ∧
    prod.map (variableConstructor A) (variableConstructor A) ≫ equalityConstructor A ≫ h.f.2 =
      prod.map (variableConstructor B) (variableConstructor B) ≫ equalityConstructor B

private theorem variable_equality {E : Type*} [Category* E] [HasFiniteLimits E]
    [HasFiniteCoproducts E] {Ø V X : E} {A B : AlgebraWithEmpty Ø V X} (h : A ⟶ B) :
    ConstructorEquations h := by
  refine ⟨hom_variable h, ?_⟩
  rw [hom_equality h, prod.map_map_assoc, hom_variable h]

variable (D Z : Object)

local notation "S" => ForkCategoricalSyntax.categoricalSyntax D
local notation "C" => NullaryInterpretation.parameterAlgebra S Z
local notation "Alg" => AlgebraWithEmpty (constantFamily Z (⊥_ Object))
  (constantFamily Z numbers) (constantFamily Z D)

theorem parameter_fold (B : Alg) :
    ConstructorEquations (A := (C : Alg)) (B := B) (((S).stable Z).to B) :=
  variable_equality _

theorem parameter_variable_iso :
    IsIso (NullarySyntaxAlgebra.variableConstructor C) := by
  rw [NullaryInterpretation.parameter_variable]
  exact ((constantFamilyFunctor Z).mapIso (ForkCategoricalSyntax.variableIso D)).isIso_hom

theorem unique_formula (B : Alg) (h : C ⟶ B) :
    h.f.2 = ((S).foldWithParameters Z B).2 :=
  congrArg (fun k => k.2) ((S).foldWithParameters_unique Z B h.f h.h)

theorem base_fold (B : Algebra numbers D) :
    ConstructorEquations (A := (S).algebra) (B := B) ((S).initial.to B) :=
  variable_equality _

end ForkFoldCheck
