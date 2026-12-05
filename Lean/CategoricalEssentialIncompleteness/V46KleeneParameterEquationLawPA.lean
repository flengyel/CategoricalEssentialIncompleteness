/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneParameterEquationPA

/-! # The system obtained by adjoining the parameter equation

In the construction of §65, Theorem XXIII, the old system, the two function
letters, the program number and its parameter can be quantified in PA.
The principal letter of the extended system is the head of the new equation.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.ParameterEquation
open KleeneEquational.Arithmetic

def syntaxSentence (T : 𝚺₁.Semisentence 6) (R : 𝚺₁.Semisentence 5)
    (S F : 𝚫₁.Semisentence 1) (B : 𝚫₁.Semisentence 2) (P : 𝚺₁.Semisentence 2) : ArithmeticSentence :=
  “(∀ d f g e a, ∃! v, !T.val v d f g e a) ∧
    ∀ d f g e a v, !S.sigma.val d → !F.sigma.val f → !F.sigma.val g →
      !T.val v d f g e a → !S.sigma.val v ∧ !P.val f v ∧
        ∀ c, !B.sigma.val v c ↔ !B.sigma.val d c ∨ !R.val c f g e a”

private theorem syntaxSentence_eval (T : 𝚺₁.Semisentence 6) (R : 𝚺₁.Semisentence 5)
    (S F : 𝚫₁.Semisentence 1) (B : 𝚫₁.Semisentence 2) (P : 𝚺₁.Semisentence 2)
    {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (ht : ∀ v d f g e a : M, T.val.Evalb ![v,d,f,g,e,a] ↔ v=system d f g e a)
    (hr : ∀ c f g e a : M, R.val.Evalb ![c,f,g,e,a] ↔ c=row f g e a)
    (hs : ∀ d : M, S.sigma.val.Evalb ![d] ↔ systemOK d)
    (hf : ∀ f : M, F.sigma.val.Evalb ![f] ↔ letter 29 f)
    (hb : ∀ d c : M, B.sigma.val.Evalb ![d,c] ↔ memberAt d c)
    (hp : ∀ f v : M, P.val.Evalb ![f,v] ↔ f=principalFunction v) :
    M↓[ℒₒᵣ] ⊧ syntaxSentence T R S F B P := by
  simp [models_iff,syntaxSentence,ht,hr,hs,hf,hb,hp,Matrix.comp_vecCons'']
  rintro d f g e a v hd hfl hgl rfl
  exact ⟨systemOK_system hd hfl hgl e a,(principal hd hfl hgl e a).symm,members hd hfl hgl e a⟩

theorem syntax_PA : 𝗣𝗔 ⊢ syntaxSentence systemGraph rowGraph systemTest (letterDef 29)
    memberTest principalFunctionGraph := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  exact syntaxSentence_eval _ _ _ _ _ _ (systemGraph_eval (M:=M)) rowGraph_eval
    system_sigma (letter_sigma 29) member_sigma principalFunctionGraph_eval

example {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {d f g : M} (hd : systemOK d)
    (hf : letter 29 f) (hg : letter 29 g) (e a c : M) :
    memberAt (system d f g e a) c ↔ memberAt d c ∨ c=row f g e a := members hd hf hg e a c

example (d f g : ℕ) : Primrec₂ (system d f g) := system_primrec d f g

#print axioms coordinate_appendField
#print axioms length_appendField
#print axioms equationOK_row
#print axioms principal
#print axioms system_primrec
#print axioms syntax_PA

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.ParameterEquation
