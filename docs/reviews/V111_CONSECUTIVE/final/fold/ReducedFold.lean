module

public import ForkComparison

/-! # Reassembling the two-sorted morphism from the reduced formula constructor equations -/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits
open CategoricalEssentialIncompleteness.V46
open ForkFirstOrderFormula NullarySyntaxAlgebra

namespace ForkFoldCheck

universe v u

private theorem formula_unique {D : Type u} [Category.{v} D] [HasFiniteLimits D]
    [HasFiniteCoproducts D] {E V X : D} (hE : IsInitial E)
    {A B : AlgebraWithEmpty E V X} (hA : IsInitial A) [IsIso (variableConstructor A)]
    (f : A.a.2 ⟶ B.a.2)
    (he : prod.map (variableConstructor A) (variableConstructor A) ≫ equalityConstructor A ≫ f =
      prod.map (variableConstructor B) (variableConstructor B) ≫ equalityConstructor B)
    (ha : atomConstructor A ≫ f = atomConstructor B)
    (hn : negationConstructor A ≫ f = f ≫ negationConstructor B)
    (hi : implicationConstructor A ≫ f = prod.map f f ≫ implicationConstructor B)
    (hq : quantifierConstructor A ≫ f = prod.map (𝟙 V) f ≫ quantifierConstructor B) :
    f = (hA.to B).f.2 := by
  let v := variableConstructor A
  let a := variableConstructor B
  let t := inv v ≫ a
  have hv : v ≫ t = a := by simp only [t, IsIso.hom_inv_id_assoc]
  have hpair : equalityConstructor A ≫ f = prod.map t t ≫ equalityConstructor B := by
    apply (cancel_epi (prod.map v v)).mp
    rw [prod.map_map_assoc, hv]
    exact he
  let h := homOfConstructorsOfInitial hE (A := A) (B := B) (t, f) hv hpair ha hn hi hq
  exact congrArg (fun g : A ⟶ B => g.f.2) (hA.hom_ext h (hA.to B))

variable (D Z : Object)
local notation "S" => ForkCategoricalSyntax.categoricalSyntax D
local notation "C" => NullaryInterpretation.parameterAlgebra S Z
local notation "Alg" => AlgebraWithEmpty (constantFamily Z (⊥_ Object))
  (constantFamily Z numbers) (constantFamily Z D)

theorem reduced_formula_unique (B : Alg) (f : (C).a.2 ⟶ B.a.2)
    (he : prod.map (variableConstructor C) (variableConstructor C) ≫ equalityConstructor C ≫ f =
      prod.map (variableConstructor B) (variableConstructor B) ≫ equalityConstructor B)
    (ha : atomConstructor C ≫ f = atomConstructor B)
    (hn : negationConstructor C ≫ f = f ≫ negationConstructor B)
    (hi : implicationConstructor C ≫ f = prod.map f f ≫ implicationConstructor B)
    (hq : quantifierConstructor C ≫ f =
      prod.map (𝟙 (constantFamily Z numbers)) f ≫ quantifierConstructor B) :
    f = ((S).foldWithParameters Z B).2 := by
  let := parameter_variable_iso D Z
  exact formula_unique (constantInitial Z) ((S).stable Z) f he ha hn hi hq

end ForkFoldCheck
