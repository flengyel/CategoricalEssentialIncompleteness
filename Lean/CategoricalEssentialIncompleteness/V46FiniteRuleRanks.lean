/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module
public import CategoricalEssentialIncompleteness.V46Inference
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-! # A rank on finite derivations with unary and binary rules

An algebra for the root, successor and binary size operations gives a fold
on every initial proof algebra. Each child then has smaller size than its
parent in any interpretation that realizes these operations on natural numbers. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u w
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.FiniteRuleRanks
variable {C : Type u} [Category.{v} C] [Regular C]

structure Operations (C : Type u) [Category.{v} C] [Regular C] where
  carrier : C
  leaf : ⊤_ C ⟶ carrier
  unary : carrier ⟶ carrier
  binary : carrier ⨯ carrier ⟶ carrier

variable (O : Operations C)
variable {F : C} (R : RulePresentation F 2)
def carrier : Over F := Over.mk (prod.fst : F ⨯ O.carrier ⟶ F)

def sizeStep : (i : Fin 3) → R.ruleObject (carrier O) i ⟶ O.carrier :=
  Fin.cases (terminal.from _ ≫ O.leaf)
    (Fin.cases (pullback.snd _ _ ≫ prod.snd ≫ O.unary)
      (Fin.cases (pullback.snd _ _ ≫ prod.map prod.snd prod.snd ≫ O.binary) (fun i => i.elim0)))

variable [HasFiniteCoproducts C]
def algebra : Endofunctor.Algebra R.inference where
  a := carrier O
  str := Over.homMk
    (Sigma.desc fun i => prod.lift (R.ruleConclusion (carrier O) i) (sizeStep O R i))
    (by apply Sigma.hom_ext; intro i; simp [carrier, RulePresentation.inference])

variable (A : Endofunctor.Algebra R.inference) (hA : IsInitial A)
abbrev fold := (hA.to (algebra O R)).f
def size : A.a.left ⟶ O.carrier := (fold O R A hA).left ≫ prod.snd

def constructor (i : Fin 3) : R.ruleObject A.a i ⟶ A.a.left :=
  Sigma.ι (R.ruleObject A.a) i ≫ A.str.left
abbrev children (i : Fin 3) : R.ruleObject A.a i ⟶ finitePower A.a.left i.val :=
  pullback.snd (R.premises i) (finitePowerMap A.a.hom i.val)

private theorem constructor_size (i : Fin 3) :
    constructor R A i ≫ size O R A hA = R.ruleMap (fold O R A hA) i ≫ sizeStep O R i := by
  have h := congrArg Over.Hom.left (hA.to (algebra O R)).h.symm
  have hi := congrArg (fun f => Sigma.ι (R.ruleObject A.a) i ≫ f ≫ prod.snd) h
  simpa [constructor, size, fold, algebra, RulePresentation.inference, Category.assoc] using hi

@[reassoc] theorem unary_size : constructor R A 1 ≫ size O R A hA =
    children R A 1 ≫ size O R A hA ≫ O.unary := by
  rw [constructor_size]
  change R.ruleMap (fold O R A hA) 1 ≫ pullback.snd _ _ ≫ prod.snd ≫ O.unary = _
  rw [← Category.assoc,RulePresentation.ruleMap_snd]
  simp only [finitePowerMap, size, children, Category.assoc]

@[reassoc] theorem binary_size : constructor R A 2 ≫ size O R A hA =
    children R A 2 ≫ prod.map (size O R A hA) (size O R A hA) ≫ O.binary := by
  rw [constructor_size]
  change R.ruleMap (fold O R A hA) 2 ≫ pullback.snd _ _ ≫ prod.map prod.snd prod.snd ≫ O.binary = _
  rw [← Category.assoc,RulePresentation.ruleMap_snd]
  simp only [finitePowerMap, size, children, Category.assoc, prod.map_map_assoc]

variable (K : C ⥤ Type w)
structure Interpretation where
  value : K.obj O.carrier → ℕ
  unary_lt : ∀ x, value x < value (K.map O.unary x)
  binary_left_lt : ∀ x, value (K.map prod.fst x) < value (K.map O.binary x)
  binary_right_lt : ∀ x, value (K.map prod.snd x) < value (K.map O.binary x)
end CategoricalEssentialIncompleteness.V46.FiniteRuleRanks
