/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneGroundParameterPA

/-! # A PA parameter equation for two ground facts

One total Σ₁ representation specializes both consistent and contradictory
pairs of ground facts. The same formula sends a malformed system to zero,
whose computation graph is empty.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped Classical
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.GroundSection
open KleeneEquational.Arithmetic

def readFormula (A : 𝚺₁.Semisentence 3) (I : 𝚺₁.Semisentence 2) : 𝚺₁.Semisentence 4 :=
  .mkSigma “p u v z. ∃ c d l x r s, !A.val c 0 z ∧ !A.val d 1 z ∧ !A.val l 1 c ∧
    !A.val x 1 l ∧ !A.val r 2 c ∧ !A.val s 2 d ∧ !I.val p x ∧ !I.val u r ∧ !I.val v s”

def readGraph := readFormula componentGraph inverseGraph

def twoFactsFormula (F A H : 𝚺₁.Semisentence 3) : 𝚺₁.Semisentence 4 :=
  .mkSigma “t b u v. ∃ d e c, !F.val d b u ∧ !F.val e b v ∧ !A.val c 0 e ∧ !H.val t d c”

def twoFactsGraph := twoFactsFormula programGraph componentGraph appendGraph

def specializeFormula (R T : 𝚺₁.Semisentence 4) (B F : 𝚺₁.Semisentence 3) : 𝚺₁.Semisentence 3 :=
  .mkSigma “j z a. ∃ p u v i k t, !R.val p u v z ∧ !B.val p i k ∧ !T.val t p u v ∧
    ((¬(z=t ∧ i=a) ∧ j=0) ∨ ((z=t ∧ i=a) ∧
    ((u≤v ∧ !F.val j k u) ∨ (v<u ∧ !F.val j k v))))”

def specializeGraph := specializeFormula readGraph twoFactsGraph ExponentialPairing.graph programGraph

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance groundParameterGraphISigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

private theorem readFormula_eval (A : 𝚺₁.Semisentence 3) (I : 𝚺₁.Semisentence 2)
    (ha : ∀ c i z : M, A.val.Evalb ![c,i,z] ↔ c=coordinate i z)
    (hi : ∀ n x : M, I.val.Evalb ![n,x] ↔ n=Rules.inverseValue x) (p u v z : M) :
    (readFormula A I).val.Evalb ![p,u,v,z] ↔ p=readInput z ∧ u=readOutput 0 z ∧ v=readOutput 1 z := by
  simp [readFormula,ha,hi,readInput,readOutput,Matrix.comp_vecCons'']

@[simp] theorem readGraph_eval (p u v z : M) :
    readGraph.val.Evalb ![p,u,v,z] ↔ p=readInput z ∧ u=readOutput 0 z ∧ v=readOutput 1 z :=
  readFormula_eval componentGraph inverseGraph componentGraph_eval Rules.inverseValue_iff p u v z

private theorem twoFactsFormula_eval (F A H : 𝚺₁.Semisentence 3)
    (hf : ∀ d b u : M, F.val.Evalb ![d,b,u] ↔ d=program b u)
    (ha : ∀ c i e : M, A.val.Evalb ![c,i,e] ↔ c=coordinate i e)
    (hh : ∀ t d c : M, H.val.Evalb ![t,d,c] ↔ t=appendField d c) (t b u v : M) :
    (twoFactsFormula F A H).val.Evalb ![t,b,u,v] ↔ t=twoFacts b u v := by
  have hr (i j : M) : coordinate 0 (program i j)=equation i j := coordinate_zero_power _
  simp [twoFactsFormula,hf,ha,hh,hr,←twoFacts_append,Matrix.comp_vecCons'']

@[simp] theorem twoFactsGraph_eval (t b u v : M) : twoFactsGraph.val.Evalb ![t,b,u,v] ↔ t=twoFacts b u v :=
  twoFactsFormula_eval programGraph componentGraph appendGraph programGraph_eval componentGraph_eval appendGraph_eval
    t b u v

private theorem specialize_cases (C : Prop) [Decidable C] (j k u v : M) :
    ((¬C ∧ j=0) ∨ (C ∧ ((u≤v ∧ j=program k u) ∨ (v<u ∧ j=program k v)))) ↔
    j=(if C then program k (min u v) else 0) := by
  by_cases hc : C
  · by_cases h : u≤v
    · simp [hc,h,not_lt_of_ge h]
    · have hv := lt_of_not_ge h
      simp [hc,h,hv,min_eq_right hv.le]
  · simp [hc]

private theorem specializeFormula_eval (R T : 𝚺₁.Semisentence 4) (B F : 𝚺₁.Semisentence 3)
    (hr : ∀ p u v z : M, R.val.Evalb ![p,u,v,z] ↔ p=readInput z ∧ u=readOutput 0 z ∧ v=readOutput 1 z)
    (ht : ∀ t b u v : M, T.val.Evalb ![t,b,u,v] ↔ t=twoFacts b u v)
    (hb : ∀ p i k : M, B.val.Evalb ![p,i,k] ↔ i=(components p).1 ∧ k=(components p).2)
    (hf : ∀ j k u : M, F.val.Evalb ![j,k,u] ↔ j=program k u) (j z a : M) :
    (specializeFormula R T B F).val.Evalb ![j,z,a] ↔ j=specialize z a := by
  have hh := specialize_cases
    (z=twoFacts (readInput z) (readOutput 0 z) (readOutput 1 z) ∧ (components (readInput z)).1=a)
    j (components (readInput z)).2 (readOutput 0 z) (readOutput 1 z)
  rw [not_and_or] at hh
  simpa [specializeFormula,hr,ht,hb,hf,specialize,Matrix.comp_vecCons''] using hh

@[simp] theorem specializeGraph_eval (j z a : M) : specializeGraph.val.Evalb ![j,z,a] ↔ j=specialize z a :=
  specializeFormula_eval readGraph twoFactsGraph ExponentialPairing.graph programGraph readGraph_eval
    twoFactsGraph_eval (fun p i k => (ExponentialPairing.graph_eval p i k).trans (components_iff p i k))
    programGraph_eval j z a

end Models

def specializationSentence (S B G : 𝚺₁.Semisentence 3) (T : 𝚺₁.Semisentence 4)
    (D : 𝚫₁.Semisentence 1) : ArithmeticSentence :=
  “(∀ z a, ∃! j, !S.val j z a) ∧ ∀ z a j, !S.val j z a → ∀ x y p, !B.val p a x →
    (¬!D.sigma.val z ∨ (∃ b u v, !T.val z b u v)) → (!G.val j x y ↔ !G.val z p y)”

def specializationLaws := specializationSentence specializeGraph ExponentialPairing.graph computationGraph
  twoFactsGraph systemTest

private theorem specializationSentence_proof {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (S B G : 𝚺₁.Semisentence 3) (T : 𝚺₁.Semisentence 4) (D : 𝚫₁.Semisentence 1)
    (hs : ∀ j z a : M, S.val.Evalb ![j,z,a] ↔ j=specialize z a)
    (hb : ∀ p a x : M, B.val.Evalb ![p,a,x] ↔ p=ExponentialPairing.code a x)
    (hg : ∀ e x y : M, G.val.Evalb ![e,x,y] ↔ computationGraph.val.Evalb ![e,x,y])
    (ht : ∀ z b u v : M, T.val.Evalb ![z,b,u,v] ↔ z=twoFacts b u v)
    (hd : ∀ z : M, D.sigma.val.Evalb ![z] ↔ systemOK z) :
    M↓[ℒₒᵣ] ⊧ specializationSentence S B G T D := by
  simp [models_iff,specializationSentence,hs,hb,hg,ht,hd,Matrix.comp_vecCons'']
  rintro z a x y (hz | ⟨b,u,v,rfl⟩)
  · exact specialization_malformed hz a x y
  · exact specialization_twoFacts b u v a x y

theorem specialization_PA : 𝗣𝗔 ⊢ specializationLaws := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  exact specializationSentence_proof specializeGraph ExponentialPairing.graph computationGraph twoFactsGraph systemTest
    (specializeGraph_eval (M := M)) ExponentialPairing.graph_eval (fun _ _ _ => Iff.rfl) twoFactsGraph_eval system_sigma

example : Primrec₂ (specialize (M := ℕ)) := specialize_primrec
example : 𝗣𝗔 ⊢ specializationSentence specializeGraph ExponentialPairing.graph computationGraph
    twoFactsGraph systemTest := specialization_PA

#print axioms graph_empty_of_malformed
#print axioms specialize_primrec
#print axioms specialization_malformed
#print axioms specialization_twoFacts
#print axioms specialization_PA

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.GroundSection
