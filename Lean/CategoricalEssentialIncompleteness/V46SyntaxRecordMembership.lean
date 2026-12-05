/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46SyntaxPolynomialRecords
public import CategoricalEssentialIncompleteness.V46SyntacticSyntaxAcceptance

/-! # The original coefficient object of each syntax record -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FailureOfComposition.CodedObjectMembership
namespace CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords
open SyntacticPredicates SyntacticSyntax SyntacticSyntax.Coding
open Constructor

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {d : ℕ}

def Allowed (V : Carrier) (σ π : ℕ → Carrier) : Constructor d → M → Prop
  | .variableName,x | .quantifier,x => V.val.Evalb ![x]
  | .functionSymbol k,x => (σ k).val.Evalb ![x]
  | .relationSymbol k,x => (π k).val.Evalb ![x]
  | .equality,_ | .negation,_ | .implication,_ => True

abbrev Erased (p : RawPolynomial) (v : M) :=
  (rawCarrier zeroCarrier zeroCarrier p).val.Evalb ![v]

@[simp] theorem pair_zeroes : ⟪(0 : M),0⟫ = 0 := by simp [Arithmetic.pair]

theorem erasedPower (p : RawPolynomial) (hp : ∀ z : M, Erased p z ↔ z = 0)
    (n : ℕ) (v : M) : Erased (SyntaxPolynomial.power p n) v ↔ v = 0 := by
  induction n generalizing v with
  | zero => simp [Erased,SyntaxPolynomial.power,rawCarrier]
  | succ n ih =>
    cases n with
    | zero => exact hp v
    | succ n =>
      change (rawCarrier zeroCarrier zeroCarrier
        (.product (SyntaxPolynomial.power p (n+1)) p)).val.Evalb ![v] ↔ _
      rw [rawCarrier_product_eval]
      change (∃ x y : M, v = ⟪x,y⟫ ∧ Erased (SyntaxPolynomial.power p (n+1)) x ∧ Erased p y) ↔ _
      simp [ih,hp]

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem termErased (v : M) : Erased .term v ↔ v = 0 := by simp [Erased,rawCarrier,zeroCarrier]
omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem formulaErased (v : M) : Erased .formula v ↔ v = 0 := by simp [Erased,rawCarrier,zeroCarrier]

theorem arityShape (σ : ℕ → Carrier) (n : ℕ) (x : M) :
    Erased (SyntaxPolynomial.constructors σ n) x ↔
      ∃ (k : Fin (n+1)) (l : M), x = arityInput n k ⟪l,0⟫ ∧ (σ k).val.Evalb ![l] := by
  induction n generalizing x with
  | zero =>
    change Erased (.product (.coefficient (σ 0)) (SyntaxPolynomial.power .term 0)) x ↔ _
    rw [Erased,rawCarrier_product_eval]
    constructor
    · rintro ⟨l,y,h,hl,hy⟩
      obtain rfl := (erasedPower .term termErased 0 y).mp hy
      exact ⟨0,l,h,hl⟩
    · rintro ⟨k,l,h,hl⟩
      obtain rfl := Fin.eq_zero k
      exact ⟨l,0,h,hl,(erasedPower .term termErased 0 (0 : M)).mpr rfl⟩
  | succ n ih =>
    change Erased (.sum (SyntaxPolynomial.constructors σ n)
      (.product (.coefficient (σ (n+1))) (SyntaxPolynomial.power .term (n+1)))) x ↔ _
    rw [Erased,rawCarrier_sum_eval]
    constructor
    · rintro (⟨v,rfl,hv⟩ | ⟨v,rfl,hv⟩)
      · obtain ⟨k,l,rfl,hl⟩ := (ih v).mp hv
        exact ⟨k.castSucc,l,by simp [arityInput],hl⟩
      · obtain ⟨l,y,rfl,hl,hy⟩ := (rawCarrier_product_eval _ _ _ _ v).mp hv
        obtain rfl := (erasedPower .term termErased (n+1) y).mp hy
        exact ⟨Fin.last (n+1),l,by simp [arityInput],hl⟩
    · rintro ⟨k,l,rfl,hl⟩
      revert hl
      refine Fin.lastCases ?_ (fun j => ?_) k
      · intro hl
        apply Or.inr
        exact ⟨⟪l,0⟫,by simp [arityInput],(rawCarrier_product_eval _ _ _ _ _).mpr
          ⟨l,0,rfl,hl,(erasedPower .term termErased _ (0 : M)).mpr rfl⟩⟩
      · intro hl
        exact Or.inl ⟨_,by simp [arityInput],(ih _).mpr ⟨j,l,rfl,hl⟩⟩

end CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords
