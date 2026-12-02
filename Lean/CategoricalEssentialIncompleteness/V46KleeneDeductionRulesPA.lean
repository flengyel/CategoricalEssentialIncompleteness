/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneEquationalConclusionsPA
public import CategoricalEssentialIncompleteness.V46KleeneEquationalDeductions

/-! # The local data for Kleene's three deduction rules

Df12 encodes a leaf, a unary inference and a binary inference by tuples
of lengths one, two and three. The rule data recover their children and
their conclusions by prime exponents. The membership and immediate-inference
tests use primitive-recursion codes for Df6, Df9 and Df10.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped Classical
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.Rules
open PrimitiveRecursiveTags
open KleeneEquational.Arithmetic

def binaryCode (P : ℕ → ℕ → Prop) (h : PrimrecRel P) : Code :=
  codeFor (Primrec.nat_iff.mp (Primrec.ite (h.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)) (Primrec.const 1) (Primrec.const 0)))

def ternaryCode (P : ℕ → ℕ → ℕ → Prop) (h : PrimrecPred (fun p : ℕ × ℕ × ℕ => P p.1 p.2.1 p.2.2)) : Code :=
  codeFor (Primrec.nat_iff.mp (Primrec.ite (h.comp ((Primrec.fst.comp Primrec.unpair).pair
    (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))) (Primrec.const 1) (Primrec.const 0)))

def member := binaryCode systemMember systemMember_primrec
def unary := binaryCode unaryInference unaryInference_primrec
def binary := ternaryCode binaryInference binaryInference_primrec

def leafData : 𝚺₁.Semisentence 4 := let B := member.graph
  .mkSigma “i k w z. ∃ c p, !exponentGraph.val c 2 w ∧ !powerGraph.val k c 2 ∧
    !pairDef.val p z c ∧ !B.val i p”

def unaryData : 𝚺₁.Semisentence 4 := let B := unary.graph
  .mkSigma “i s k w. ∃ c d a b p, !exponentGraph.val c 2 w ∧ !exponentGraph.val s 3 w ∧
    !exponentGraph.val d 2 s ∧ !powerGraph.val a c 2 ∧ !powerGraph.val b s 3 ∧ k=a*b ∧
    !pairDef.val p c d ∧ !B.val i p”

def binaryData : 𝚺₁.Semisentence 5 := let B := binary.graph
  .mkSigma “i s t k w. ∃ c d e a b h v p,
    !exponentGraph.val c 2 w ∧ !exponentGraph.val s 3 w ∧ !exponentGraph.val t 5 w ∧
    !exponentGraph.val d 2 s ∧ !exponentGraph.val e 2 t ∧
    !powerGraph.val a c 2 ∧ !powerGraph.val b s 3 ∧ !powerGraph.val h t 5 ∧ k=a*(b*h) ∧
    !pairDef.val v d e ∧ !pairDef.val p c v ∧ !B.val i p”

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def valuation (p : ℕ) (hp : 1<p) (n : M) : M :=
  Classical.choose (exponent_existsUnique (p:M) n (by exact_mod_cast hp)).exists

theorem valuation_iff (p : ℕ) (hp : 1<p) (a n : M) :
    exponentGraph.val.Evalb ![a,(p:M),n] ↔ a=valuation p hp n := by
  have H := exponent_existsUnique (p:M) n (by exact_mod_cast hp)
  have hv : exponentGraph.val.Evalb ![valuation p hp n,(p:M),n] := Classical.choose_spec H.exists
  exact ⟨fun h => H.unique h hv,fun h => h ▸ hv⟩

abbrev root (w : M) : M := valuation 2 (by decide) w
abbrev left (w : M) : M := valuation 3 (by decide) w
abbrev right (w : M) : M := valuation 5 (by decide) w

@[simp] theorem root_iff (a w : M) : exponentGraph.val.Evalb ![a,2,w] ↔ a=root w :=
  valuation_iff 2 (by decide) a w
@[simp] theorem left_iff (a w : M) : exponentGraph.val.Evalb ![a,3,w] ↔ a=left w :=
  valuation_iff 3 (by decide) a w
@[simp] theorem right_iff (a w : M) : exponentGraph.val.Evalb ![a,5,w] ↔ a=right w :=
  valuation_iff 5 (by decide) a w

theorem leafData_eval (i k w z : M) : leafData.val.Evalb ![i,k,w,z] ↔
    k=power 2 (root w) ∧ i=interpret member ⟪z,root w⟫ := by
  simp [leafData,numeral_eq_natCast_app]

theorem unaryData_eval (i s k w : M) : unaryData.val.Evalb ![i,s,k,w] ↔
    s=left w ∧ k=power 2 (root w)*power 3 s ∧ i=interpret unary ⟪root w,root s⟫ := by
  simp [unaryData,numeral_eq_natCast_app]

theorem binaryData_eval (i s t k w : M) : binaryData.val.Evalb ![i,s,t,k,w] ↔
    s=left w ∧ t=right w ∧ k=deductionNumber (root w) s t ∧
    i=interpret binary ⟪root w,⟪root s,root t⟫⟫ := by
  simp [binaryData,numeral_eq_natCast_app,deductionNumber]

end Models

theorem root_nat (w : ℕ) : root w = component 0 w := by
  symm
  apply (root_iff _ _).mp
  simp [exponent_nat _ _ _ (by decide : Nat.Prime 2),component]

theorem left_nat (w : ℕ) : left w = component 1 w := by
  symm
  apply (left_iff _ _).mp
  simp [exponent_nat _ _ _ (by decide : Nat.Prime 3),component]

theorem right_nat (w : ℕ) : right w = component 2 w := by
  symm
  apply (right_iff _ _).mp
  simp [exponent_nat _ _ _ (by decide : Nat.Prime 5),component]

theorem binaryCode_nat (P : ℕ → ℕ → Prop) (h : PrimrecRel P) (a b : ℕ) :
    interpret (binaryCode P h) ⟪a,b⟫ = 1 ↔ P a b := by
  by_cases hp : P a b <;> simp [binaryCode,interpret_nat,codeFor_spec,nat_pair_eq,hp]

theorem ternaryCode_nat (P : ℕ → ℕ → ℕ → Prop)
    (h : PrimrecPred (fun p : ℕ × ℕ × ℕ => P p.1 p.2.1 p.2.2)) (a b c : ℕ) :
    interpret (ternaryCode P h) ⟪a,⟪b,c⟫⟫ = 1 ↔ P a b c := by
  by_cases hp : P a b c <;> simp [ternaryCode,interpret_nat,codeFor_spec,nat_pair_eq,hp]

end CategoricalEssentialIncompleteness.V46.KleeneEquational.Rules
