/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module
public import CategoricalEssentialIncompleteness.V46FiniteRuleRanks
public import CategoricalEssentialIncompleteness.V46NumericalUnderlying
public import CategoricalEssentialIncompleteness.V46NumericalArithmeticGeometry

/-! # Numerical ranks for unary and binary derivations

A leaf has size zero, a unary node adds one to the child's size, and a
binary node adds one to the sum of the child sizes. These operations
are computable on the original tuple carriers. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u v' u' w
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.FiniteRuleRanks
open NumericalTuples

abbrev numbers : Object := ⟨1,Set.univ,REPred.const True⟩

def zero {X : Object} : X ⟶ numbers :=
  ⟨fun _ => ⟨(0 : ℕ),Set.mem_univ _⟩, ⟨fun _ => Part.some (0 : ℕ),Computable.const (0 : ℕ),fun _ => rfl⟩⟩

def successor : numbers ⟶ numbers :=
  ⟨fun n => ⟨Nat.succ n.val,Set.mem_univ _⟩,⟨fun n : ℕ => Part.some (Nat.succ n),Primrec.succ.to_comp,fun _ => rfl⟩⟩

def binary {X : Object} (l r : X ⟶ numbers) : X ⟶ numbers where
  toFun x := ⟨Nat.succ (Nat.add (l.toFun x).val (r.toFun x).val),Set.mem_univ _⟩
  represented := by
    obtain ⟨p,hp,hl⟩ := l.represented
    obtain ⟨q,hq,hr⟩ := r.represented
    let f (x : Tuple X.dimension) (a : ℕ) := (q x).map (fun b => a + b + 1)
    have hf : Partrec₂ f := ((hq.comp Computable.fst).map
      ((Primrec.succ.to_comp.comp
        (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)).to₂)).to₂
    refine ⟨fun x => (p x).bind (f x),hp.bind hf,?_⟩
    intro x
    simp only [hl,Part.bind_some,f,hr,Part.map_some]
    rfl

def numerical : Operations Object := ⟨numbers,zero,successor,binary prod.fst prod.snd⟩

theorem lt_sum_left (a b : ℕ) : a < Nat.succ (Nat.add a b) := by
  change a < a+b+1
  omega
theorem lt_sum_right (a b : ℕ) : b < Nat.succ (Nat.add a b) := by
  change b < a+b+1
  omega

def numericalInterpretation : Interpretation numerical NumericalUnderlying.functor where
  value x := x.val
  unary_lt _ := Nat.lt_succ_self _
  binary_left_lt _ := lt_sum_left _ _
  binary_right_lt _ := lt_sum_right _ _

variable {C : Type u} [Category.{v} C] [Regular C] {D : Type u'} [Category.{v'} D] [Regular D]
variable (O : Operations C) (J : C ⥤ D) [PreservesFiniteLimits J]

abbrev Operations.map : Operations D where
  carrier := J.obj O.carrier
  leaf := inv (terminalComparison J) ≫ J.map O.leaf
  unary := J.map O.unary
  binary := inv (prodComparison J O.carrier O.carrier) ≫ J.map O.binary

variable {U : C ⥤ Type w} (K : D ⥤ Type w) (e : J ⋙ K ≅ U)
variable (v : Interpretation O U)

omit [Regular C] [Regular D] [PreservesFiniteLimits J] in
private theorem chart_natural {X Y : C} (f : X ⟶ Y) (x : K.obj (J.obj X)) :
    (e.app Y).hom (K.map (J.map f) x) = U.map f ((e.app X).hom x) :=
  ConcreteCategory.congr_hom (e.hom.naturality f) x

omit [Regular D] in
private theorem chart_projection (l : O.carrier ⨯ O.carrier ⟶ O.carrier)
    (m : J.obj O.carrier ⨯ J.obj O.carrier ⟶ J.obj O.carrier)
    (hm : prodComparison J O.carrier O.carrier ≫ m = J.map l)
    (x : K.obj (J.obj O.carrier ⨯ J.obj O.carrier)) :
    U.map l ((e.app _).hom (K.map (inv (prodComparison J O.carrier O.carrier)) x)) =
      (e.app O.carrier).hom (K.map m x) := by
  rw [← chart_natural J K e,← Functor.map_comp_apply,← hm,IsIso.inv_hom_id_assoc]

def Interpretation.map : Interpretation (O.map J) K where
  value x := v.value ((e.app O.carrier).hom x)
  unary_lt x := by
    change v.value _ < v.value ((e.app _).hom (K.map (J.map O.unary) x))
    rw [chart_natural J K e]
    exact v.unary_lt _
  binary_left_lt x := by
    change v.value ((e.app _).hom (K.map prod.fst x)) <
      v.value ((e.app _).hom (K.map (inv (prodComparison J O.carrier O.carrier) ≫ J.map O.binary) x))
    rw [Functor.map_comp_apply,chart_natural J K e,← chart_projection O J K e prod.fst prod.fst
      (prodComparison_fst J O.carrier O.carrier)]
    exact v.binary_left_lt _
  binary_right_lt x := by
    change v.value ((e.app _).hom (K.map prod.snd x)) <
      v.value ((e.app _).hom (K.map (inv (prodComparison J O.carrier O.carrier) ≫ J.map O.binary) x))
    rw [Functor.map_comp_apply,chart_natural J K e,← chart_projection O J K e prod.snd prod.snd
      (prodComparison_snd J O.carrier O.carrier)]
    exact v.binary_right_lt _

end CategoricalEssentialIncompleteness.V46.FiniteRuleRanks
