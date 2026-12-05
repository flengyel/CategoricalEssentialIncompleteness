/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneInitialDeductionPA
public import CategoricalEssentialIncompleteness.V46KleeneBinaryInferencePA

/-! # The immediate subdeductions in Kleene's Df12

Kleene, *Introduction to Metamathematics*, §56, pp. 278–279, puts the
conclusion in the first field of a deduction and its premises in the next
one or two fields. Their conclusions must pass Df9 or Df10. The witnesses
in the formulas below are the prime coordinates of the original node.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
open KleeneEquational.Arithmetic

def unaryNodeFormula (A P : 𝚺₁.Semisentence 3) (U : 𝚫₁.Semisentence 2) : 𝚫₁.Semisentence 2 := .mkDelta
  (.mkSigma “w s. ∃ h, !A.val h 1 w ∧ ∃ c, !A.val c 0 w ∧ ∃ d, !A.val d 0 s ∧
    ∃ a, !P.val a c 2 ∧ ∃ b, !P.val b s 3 ∧ s=h ∧ w=a*b ∧ !U.sigma.val c d”)
  (.mkPi “w s. ∀ h, !A.val h 1 w → ∀ c, !A.val c 0 w → ∀ d, !A.val d 0 s →
    ∀ a, !P.val a c 2 → ∀ b, !P.val b s 3 → s=h ∧ w=a*b ∧ !U.pi.val c d”)

def binaryNodeFormula (A P : 𝚺₁.Semisentence 3) (B : 𝚫₁.Semisentence 3) : 𝚫₁.Semisentence 3 := .mkDelta
  (.mkSigma “w s t. ∃ h, !A.val h 1 w ∧ ∃ j, !A.val j 2 w ∧ ∃ c, !A.val c 0 w ∧
    ∃ d, !A.val d 0 s ∧ ∃ e, !A.val e 0 t ∧ ∃ a, !P.val a c 2 ∧
    ∃ b, !P.val b s 3 ∧ ∃ f, !P.val f t 5 ∧ s=h ∧ t=j ∧ w=a*(b*f) ∧ !B.sigma.val c d e”)
  (.mkPi “w s t. ∀ h, !A.val h 1 w → ∀ j, !A.val j 2 w → ∀ c, !A.val c 0 w →
    ∀ d, !A.val d 0 s → ∀ e, !A.val e 0 t → ∀ a, !P.val a c 2 →
    ∀ b, !P.val b s 3 → ∀ f, !P.val f t 5 → s=h ∧ t=j ∧ w=a*(b*f) ∧ !B.pi.val c d e”)

def unaryNodeTest : 𝚫₁.Semisentence 2 := unaryNodeFormula componentGraph powerGraph unaryInferenceTest

def binaryNodeTest : 𝚫₁.Semisentence 3 := binaryNodeFormula componentGraph powerGraph binaryInferenceTest

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def unaryNode (w s : M) : Prop :=
  w=power 2 (coordinate 0 w)*power 3 s ∧ unaryStep (coordinate 0 w) (coordinate 0 s)

def binaryNode (w s t : M) : Prop :=
  w=deductionNumber (coordinate 0 w) s t ∧ binaryStep (coordinate 0 w) (coordinate 0 s) (coordinate 0 t)

private theorem unaryNodeFormula_sigma (A P : 𝚺₁.Semisentence 3) (U : 𝚫₁.Semisentence 2)
    (ha : ∀ a i w : M, A.val.Evalb ![a,i,w] ↔ a=coordinate i w)
    (hp : ∀ a c b : M, P.val.Evalb ![a,c,b] ↔ a=power b c)
    (hu : ∀ c d : M, U.sigma.val.Evalb ![c,d] ↔ unaryStep c d) (w s : M) :
    (unaryNodeFormula A P U).sigma.val.Evalb ![w,s] ↔ s=coordinate 1 w ∧ unaryNode w s := by
  simp [unaryNodeFormula,ha,hp,hu,unaryNode,numeral_eq_natCast_app]

private theorem unaryNodeFormula_pi (A P : 𝚺₁.Semisentence 3) (U : 𝚫₁.Semisentence 2)
    (ha : ∀ a i w : M, A.val.Evalb ![a,i,w] ↔ a=coordinate i w)
    (hp : ∀ a c b : M, P.val.Evalb ![a,c,b] ↔ a=power b c)
    (hu : ∀ c d : M, U.pi.val.Evalb ![c,d] ↔ unaryStep c d) (w s : M) :
    (unaryNodeFormula A P U).pi.val.Evalb ![w,s] ↔ s=coordinate 1 w ∧ unaryNode w s := by
  simp [unaryNodeFormula,ha,hp,hu,unaryNode,numeral_eq_natCast_app]

private theorem binaryNodeFormula_sigma (A P : 𝚺₁.Semisentence 3) (B : 𝚫₁.Semisentence 3)
    (ha : ∀ a i w : M, A.val.Evalb ![a,i,w] ↔ a=coordinate i w)
    (hp : ∀ a c b : M, P.val.Evalb ![a,c,b] ↔ a=power b c)
    (hb : ∀ c d e : M, B.sigma.val.Evalb ![c,d,e] ↔ binaryStep c d e) (w s t : M) :
    (binaryNodeFormula A P B).sigma.val.Evalb ![w,s,t] ↔
      s=coordinate 1 w ∧ t=coordinate 2 w ∧ binaryNode w s t := by
  simp [binaryNodeFormula,ha,hp,hb,binaryNode,deductionNumber,numeral_eq_natCast_app]

private theorem binaryNodeFormula_pi (A P : 𝚺₁.Semisentence 3) (B : 𝚫₁.Semisentence 3)
    (ha : ∀ a i w : M, A.val.Evalb ![a,i,w] ↔ a=coordinate i w)
    (hp : ∀ a c b : M, P.val.Evalb ![a,c,b] ↔ a=power b c)
    (hb : ∀ c d e : M, B.pi.val.Evalb ![c,d,e] ↔ binaryStep c d e) (w s t : M) :
    (binaryNodeFormula A P B).pi.val.Evalb ![w,s,t] ↔
      s=coordinate 1 w ∧ t=coordinate 2 w ∧ binaryNode w s t := by
  simp [binaryNodeFormula,ha,hp,hb,binaryNode,deductionNumber,numeral_eq_natCast_app]

@[simp] theorem unaryNode_sigma (w s : M) : unaryNodeTest.sigma.val.Evalb ![w,s] ↔
    s=coordinate 1 w ∧ unaryNode w s :=
  unaryNodeFormula_sigma componentGraph powerGraph unaryInferenceTest componentGraph_eval powerGraph_eval unaryInference_sigma w s

@[simp] theorem unaryNode_pi (w s : M) : unaryNodeTest.pi.val.Evalb ![w,s] ↔
    s=coordinate 1 w ∧ unaryNode w s :=
  unaryNodeFormula_pi componentGraph powerGraph unaryInferenceTest componentGraph_eval powerGraph_eval unaryInference_pi w s

@[simp] theorem binaryNode_sigma (w s t : M) : binaryNodeTest.sigma.val.Evalb ![w,s,t] ↔
    s=coordinate 1 w ∧ t=coordinate 2 w ∧ binaryNode w s t :=
  binaryNodeFormula_sigma componentGraph powerGraph binaryInferenceTest componentGraph_eval powerGraph_eval binaryInference_sigma w s t

@[simp] theorem binaryNode_pi (w s t : M) : binaryNodeTest.pi.val.Evalb ![w,s,t] ↔
    s=coordinate 1 w ∧ t=coordinate 2 w ∧ binaryNode w s t :=
  binaryNodeFormula_pi componentGraph powerGraph binaryInferenceTest componentGraph_eval powerGraph_eval binaryInference_pi w s t

theorem unaryNode_pos {w s : M} (h : unaryNode w s) : 0<w := by
  exact (mul_pos (power_pos 2 _ (by norm_num)) (power_pos 3 _ (by norm_num))).trans_eq h.1.symm

theorem binaryNode_pos {w s t : M} (h : binaryNode w s t) : 0<w := by
  exact (mul_pos (power_pos 2 _ (by norm_num))
    (mul_pos (power_pos 3 _ (by norm_num)) (power_pos 5 _ (by norm_num)))).trans_eq h.1.symm

end Models

theorem unaryNode_nat (w : ℕ) : unaryNode w (coordinate 1 w) ↔ unaryTree w := by
  simp only [unaryNode,coordinate_nat,power_nat,unaryStep_nat,unaryTree,fixedPair_value]

theorem binaryNode_nat (w : ℕ) : binaryNode w (coordinate 1 w) (coordinate 2 w) ↔ binaryTree w := by
  have h (a b c : ℕ) : fixedTriple a b c=2^a*(3^b*5^c) := by
    simp [fixedTriple,tuple,KleeneSystemCodes.primeTupleFrom]
  simp only [binaryNode,coordinate_nat,deductionNumber,power_nat,binaryStep_nat,binaryTree,h]

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
