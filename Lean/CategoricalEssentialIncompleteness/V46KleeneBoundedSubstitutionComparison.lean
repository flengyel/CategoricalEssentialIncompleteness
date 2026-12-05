/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneBoundedSubstitutionPaths
public import CategoricalEssentialIncompleteness.V46KleeneNumeralInstantiation

/-! # Comparison of bounded paths with Kleene's Df7 in a model of PA

The Df7 comparison uses two local statements. They describe an immediate
discrepancy and the corresponding operands of a pair of compounds.
Internal induction on the source expression proves the path criterion.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped Classical
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedSubstitution

/-- The free variables have the order of the literal Df7 relation. -/
def test (B : 𝚺₀.Semisentence 4) (D : 𝚺₀.Semisentence 6) : 𝚺₀.Semisentence 4 :=
  let P := pathTest B D
  .mkSigma “d e t x. ¬!P.val e d x t”

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance substitutionComparisonSigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 :=
  models_of_subtheory (U := 𝗣𝗔) inferInstance

def discrepancyRule (B : 𝚺₀.Semisentence 4) (D : 𝚺₀.Semisentence 6) (x t : M) : Prop :=
  ∀ a b : M, ¬substitutes b a t x ↔ B.val.Evalb ![a,b,x,t] ∨
    ∃ u<a, ∃ v<b, D.val.Evalb ![a,b,x,t,u,v] ∧ ¬substitutes v u t x

def operandBounds (D : 𝚺₀.Semisentence 6) (x t : M) : Prop :=
  ∀ a b u v : M, D.val.Evalb ![a,b,x,t,u,v] → 0<u ∧ 0<v ∧ u≤log a ∧ v≤log b

private theorem rule_discrepancy {B : 𝚺₀.Semisentence 4} {D : 𝚺₀.Semisentence 6}
    {x t a b S T : M} (hr : discrepancyRule B D x t)
    (hs : ∀ u<a, ∀ v, marked S T u v → ¬substitutes v u t x) :
    pathRule B D a b x t S T → ¬substitutes b a t x := by
  rintro (localFail | ⟨u,hu,v,hv,hd,hm⟩)
  · exact (hr a b).mpr (.inl localFail)
  · exact (hr a b).mpr (.inr ⟨u,hu,v,hv,hd,hs u hu v hm⟩)

theorem path_sound {B : 𝚺₀.Semisentence 4} {D : 𝚺₀.Semisentence 6} {x t : M}
    (hr : discrepancyRule B D x t) (a b : M) (hp : path B D a b x t) :
    ¬substitutes b a t x := by
  obtain ⟨S,_,T,_,_,hroot,hclosed⟩ := hp
  have allBad (u : M) : ∀ v : M, marked S T u v → ¬substitutes v u t x := by
    induction u using ISigma1.pi1_order_induction
    · let C : 𝚺₀.Semiformula M 4 := markedTest.rew Rew.emb
      let F : 𝚺₁.Semiformula M 4 := substitutionTest.sigma.rew Rew.emb
      refine ⟨.mkPi “u. ∀ v, !C.val u v &S &T → ¬!F.val v u &t &x”,?_⟩
      intro w
      simp [C,F]
    case ind u ih =>
      intro v hm
      exact rule_discrepancy hr ih (hclosed u v hm)
  exact rule_discrepancy hr (fun u _ => allBad u) hroot

theorem path_complete {B : 𝚺₀.Semisentence 4} {D : 𝚺₀.Semisentence 6} {x t : M}
    (hr : discrepancyRule B D x t) (hb : operandBounds D x t) (a b : M)
    (h : ¬substitutes b a t x) : path B D a b x t := by
  have allCases (u : M) : ∀ v : M, substitutes v u t x ∨ path B D u v x t := by
    induction u using ISigma1.pi1_order_induction
    · let C : 𝚺₀.Semiformula M 4 := (pathTest B D).rew Rew.emb
      let F : 𝚷₁.Semiformula M 4 := substitutionTest.pi.rew Rew.emb
      refine ⟨.mkPi “u. ∀ v, !F.val v u &t &x ∨ !C.val u v &x &t”,?_⟩
      intro w
      simp [C,F]
    case ind u ih =>
      intro v
      by_cases eq : substitutes v u t x
      · exact .inl eq
      · apply Or.inr
        rcases (hr u v).mp eq with localFail | ⟨c,hc,d,hd,edge,diff⟩
        · exact path_of_local localFail
        · have bounds := hb u v c d edge
          exact path_of_operand hc hd bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2 edge
            ((ih c hc d).resolve_left diff)
  exact (allCases a b).resolve_left h

theorem test_eval_of_rule {B : 𝚺₀.Semisentence 4} {D : 𝚺₀.Semisentence 6} {x t : M}
    (hr : discrepancyRule B D x t) (hb : operandBounds D x t) (d e : M) :
    (test B D).val.Evalb ![d,e,t,x] ↔ substitutes d e t x := by
  have h : path B D e d x t ↔ ¬substitutes d e t x := ⟨path_sound hr e d,path_complete hr hb e d⟩
  simp [test,h]

end Models
end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedSubstitution
