/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneDerivedEquationShapePA
public import CategoricalEssentialIncompleteness.V46KleenePrincipalComputationPA

/-! # The abbreviated numerical line of Df13

Kleene, §56, Df13, p. 278, gives the coordinate test for n inputs. In the
unary case let c be field zero of the deduction, and let l be field one
of c. Then l has length two, its head is a function letter equal to the
head of the left side of the last system equation, and its argument is the
numeral for the input. Field two of c is a numeral. The printed line also
requires Df12. At every such root the coordinate test recovers the full
equation constructor. Thus §57, p. 281, selects the same least witness.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
open KleeneEquational.Arithmetic

def coordinateConclusionFormula (A : 𝚺₁.Semisentence 3) (L P N : 𝚺₁.Semisentence 2)
    (F R : 𝚫₁.Semisentence 1) : 𝚫₁.Semisentence 3 := .mkDelta
  (.mkSigma “z x w. ∃ c, !A.val c 0 w ∧ ∃ l, !A.val l 1 c ∧ ∃ r, !A.val r 2 c ∧
    ∃ k, !L.val k l ∧ ∃ h, !A.val h 0 l ∧ ∃ a, !A.val a 1 l ∧ ∃ p, !P.val p z ∧
    ∃ n, !N.val n x ∧ k=2 ∧ !F.sigma.val h ∧ h=p ∧ a=n ∧ !R.sigma.val r”)
  (.mkPi “z x w. ∀ c, !A.val c 0 w → ∀ l, !A.val l 1 c → ∀ r, !A.val r 2 c →
    ∀ k, !L.val k l → ∀ h, !A.val h 0 l → ∀ a, !A.val a 1 l → ∀ p, !P.val p z →
    ∀ n, !N.val n x → k=2 ∧ !F.pi.val h ∧ h=p ∧ a=n ∧ !R.pi.val r”)

def coordinateConclusionTest : 𝚫₁.Semisentence 3 :=
  coordinateConclusionFormula componentGraph lengthGraph principalFunctionGraph numeralGraph (letterDef 29) numeralCodeTest

def coordinateConclusionSentence (D : 𝚫₁.Semisentence 2) (C F : 𝚫₁.Semisentence 3) : ArithmeticSentence :=
  “(∀ z x w, !F.sigma.val z x w ↔ !F.pi.val z x w) ∧
    ∀ z x w, !D.sigma.val w z → (!C.sigma.val z x w ↔ !F.sigma.val z x w)”

def coordinateConclusionLaws : ArithmeticSentence :=
  coordinateConclusionSentence deductionTest principalConclusionTest coordinateConclusionTest

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def coordinateConclusion (z x w : M) : Prop :=
  let c := coordinate 0 w
  let l := coordinate 1 c
  length l=2 ∧ letter 29 (coordinate 0 l) ∧ coordinate 0 l=principalFunction z ∧
    coordinate 1 l=numeralValue x ∧ numeralCode (coordinate 2 c)

private theorem coordinateConclusionFormula_sigma (A : 𝚺₁.Semisentence 3) (L P N : 𝚺₁.Semisentence 2)
    (F R : 𝚫₁.Semisentence 1) (ha : ∀ a i d : M, A.val.Evalb ![a,i,d] ↔ a=coordinate i d)
    (hl : ∀ k l : M, L.val.Evalb ![k,l] ↔ k=length l)
    (hp : ∀ p z : M, P.val.Evalb ![p,z] ↔ p=principalFunction z)
    (hn : ∀ n x : M, N.val.Evalb ![n,x] ↔ n=numeralValue x)
    (hf : ∀ h : M, F.sigma.val.Evalb ![h] ↔ letter 29 h)
    (hr : ∀ r : M, R.sigma.val.Evalb ![r] ↔ numeralCode r) (z x w : M) :
    (coordinateConclusionFormula A L P N F R).sigma.val.Evalb ![z,x,w] ↔ coordinateConclusion z x w := by
  simp [coordinateConclusionFormula,coordinateConclusion,ha,hl,hp,hn,hf,hr]

private theorem coordinateConclusionFormula_pi (A : 𝚺₁.Semisentence 3) (L P N : 𝚺₁.Semisentence 2)
    (F R : 𝚫₁.Semisentence 1) (ha : ∀ a i d : M, A.val.Evalb ![a,i,d] ↔ a=coordinate i d)
    (hl : ∀ k l : M, L.val.Evalb ![k,l] ↔ k=length l)
    (hp : ∀ p z : M, P.val.Evalb ![p,z] ↔ p=principalFunction z)
    (hn : ∀ n x : M, N.val.Evalb ![n,x] ↔ n=numeralValue x)
    (hf : ∀ h : M, F.pi.val.Evalb ![h] ↔ letter 29 h)
    (hr : ∀ r : M, R.pi.val.Evalb ![r] ↔ numeralCode r) (z x w : M) :
    (coordinateConclusionFormula A L P N F R).pi.val.Evalb ![z,x,w] ↔ coordinateConclusion z x w := by
  simp [coordinateConclusionFormula,coordinateConclusion,ha,hl,hp,hn,hf,hr]

@[simp] theorem coordinateConclusion_sigma (z x w : M) :
    coordinateConclusionTest.sigma.val.Evalb ![z,x,w] ↔ coordinateConclusion z x w :=
  coordinateConclusionFormula_sigma componentGraph lengthGraph principalFunctionGraph numeralGraph (letterDef 29) numeralCodeTest
    componentGraph_eval lengthGraph_eval principalFunctionGraph_eval numeralGraph_eval (letter_sigma 29) numeralCode_sigma z x w

@[simp] theorem coordinateConclusion_pi (z x w : M) :
    coordinateConclusionTest.pi.val.Evalb ![z,x,w] ↔ coordinateConclusion z x w :=
  coordinateConclusionFormula_pi componentGraph lengthGraph principalFunctionGraph numeralGraph (letterDef 29) numeralCodeTest
    componentGraph_eval lengthGraph_eval principalFunctionGraph_eval numeralGraph_eval (letter_pi 29) numeralCode_pi z x w

private theorem application_of_coordinates {l p x : M} (hlen : length l=2) (hf : letter 29 (coordinate 0 l))
    (hh : coordinate 0 l=p) (ha : coordinate 1 l=numeralValue x) : l=unaryApplicationNumber p (numeralValue x) := by
  have hhead := letter_pos (by decide : 0<29) hf
  have hl : 0<l := pos_iff_ne_zero.mpr fun hz => hhead.ne' (by rw [hz]; exact coordinate_at_zero _)
  have hfull : primeProduct l (length l)=l := by
    apply primeProduct_full hl
    intro i hi
    rw [hlen] at hi
    rcases lt_two_cases hi with rfl | rfl
    · exact hhead.ne'
    · rw [ha]; exact (numeralValue_pos x).ne'
  calc
    l = primeProduct l (length l) := hfull.symm
    _ = unaryApplicationNumber p (numeralValue x) := by rw [hlen,primeProduct_two,hh,ha]

theorem principalConclusion_iff_coordinates {z w : M} (hw : derives z w) (x : M) :
    principalConclusion z x w ↔ coordinateConclusion z x w := by
  let c := coordinate 0 w
  let l := coordinate 1 c
  let p := principalFunction z
  change (letter 29 p ∧ c=Rules.expectedEquation p x (coordinate 2 c) ∧ numeralCode (coordinate 2 c)) ↔
    length l=2 ∧ letter 29 (coordinate 0 l) ∧ coordinate 0 l=p ∧
      coordinate 1 l=numeralValue x ∧ numeralCode (coordinate 2 c)
  constructor
  · rintro ⟨hf,he,hn⟩
    have hleft : l=unaryApplicationNumber p (numeralValue x) :=
      (congrArg (coordinate 1) he).trans (equation_left _ _)
    have hh := (congrArg (coordinate 0) hleft).trans (application_head _ _)
    have ha := (congrArg (coordinate 1) hleft).trans (application_argument _ _)
    have hl := (congrArg length hleft).trans (application_length (letter_pos (by decide : 0<29) hf) (numeralValue_pos x))
    exact ⟨hl,by rw [hh]; exact hf,hh,ha,hn⟩
  · rintro ⟨hl,hf,hh,ha,hn⟩
    have hleft := application_of_coordinates hl hf hh ha
    have hshape : equationNumber l (coordinate 2 c)=c := derives_equationNumber hw
    exact ⟨by rw [←hh]; exact hf,
      hshape.symm.trans (congrArg (fun a => equationNumber a (coordinate 2 c)) hleft),hn⟩

theorem accepted_coordinates (z x w : M) : accepted z x w ↔ derives z w ∧ coordinateConclusion z x w :=
  and_congr_right fun hw => principalConclusion_iff_coordinates hw x

theorem firstAccepted_coordinates (z x w : M) : firstAccepted z x w ↔
    (derives z w ∧ coordinateConclusion z x w) ∧ ∀ t<w, ¬(derives z t ∧ coordinateConclusion z x t) := by
  simp only [firstAccepted,accepted_coordinates]

private theorem coordinateConclusionSentence_eval (D : 𝚫₁.Semisentence 2) (C F : 𝚫₁.Semisentence 3)
    (hd : ∀ w z : M, D.sigma.val.Evalb ![w,z] ↔ derives z w)
    (hc : ∀ z x w : M, C.sigma.val.Evalb ![z,x,w] ↔ principalConclusion z x w)
    (hfs : ∀ z x w : M, F.sigma.val.Evalb ![z,x,w] ↔ coordinateConclusion z x w)
    (hfp : ∀ z x w : M, F.pi.val.Evalb ![z,x,w] ↔ coordinateConclusion z x w) :
    M↓[ℒₒᵣ] ⊧ coordinateConclusionSentence D C F := by
  simp [models_iff,coordinateConclusionSentence,hd,hc,hfs,hfp]
  exact fun _ x _ hw => principalConclusion_iff_coordinates hw x

end Models

theorem coordinateConclusion_PA : 𝗣𝗔 ⊢ coordinateConclusionLaws := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  exact coordinateConclusionSentence_eval deductionTest principalConclusionTest coordinateConclusionTest
    (deduction_sigma (M := M)) principalConclusion_sigma coordinateConclusion_sigma coordinateConclusion_pi

example (z x w : ℕ) : successfulDeduction z x w ↔ deduction z w ∧ coordinateConclusionTest.pi.val.Evalb ![z,x,w] := by
  rw [←accepted_nat,accepted_coordinates,derives_nat,coordinateConclusion_pi]

#print axioms derives_equationNumber
#print axioms principalConclusion_iff_coordinates
#print axioms coordinateConclusion_PA

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
