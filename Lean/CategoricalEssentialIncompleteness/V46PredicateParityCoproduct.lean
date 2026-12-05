/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46SyntacticPredicatesExtensive
public import CategoricalEssentialIncompleteness.V46SyntacticParityComparison

/-! # The even and odd coproduct of two arithmetic predicates -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch FailureOfComposition.ConcreteEvaluator
open FailureOfComposition.CodedObjectMembership
open CategoricalEssentialIncompleteness.LocalConnectedness
open CategoricalEssentialIncompleteness.V46.SyntacticPredicates
namespace CategoricalEssentialIncompleteness.V46.PredicateInterpretation

/-- The two supports are encoded by arithmetic parity, as in the printed predicate. -/
def parityCarrier (C D : Carrier) : Carrier :=
  .mkSigma “z. (∃ x, z = 2 * x ∧ !C.val x) ∨ (∃ x, z = 2 * x + 1 ∧ !D.val x)”

section Arithmetic
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
@[simp] theorem parityCarrier_eval (C D : Carrier) (z : M) :
    (parityCarrier C D).val.Evalb ![z] ↔
    (∃ x, z = 2*x ∧ C.val.Evalb ![x]) ∨ (∃ x, z = 2*x+1 ∧ D.val.Evalb ![x]) := by
  simp [parityCarrier]

private theorem even_injective {x y : M} (h : 2*x=2*y) : x=y := by
  simpa using congrArg (fun z : M => z/2) h
private theorem odd_injective {x y : M} (h : 2*x+1=2*y+1) : x=y := by
  simpa using congrArg (fun z : M => z/2) h
private theorem even_ne_odd (x y : M) : 2*x ≠ 2*y+1 := by
  intro h
  have eq := congrArg (fun z : M => z%2) h
  simp at eq

end Arithmetic

def parityRecoding (C D : Carrier) : Graph := .mkSigma
  “z w. (∃ x, !natPairFormula.val z x 0 ∧ w = 2*x ∧ !C.val x) ∨
          (∃ x, !natPairFormula.val z x 1 ∧ w = 2*x+1 ∧ !D.val x)”

section Arithmetic
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
@[simp] theorem parityRecoding_eval (C D : Carrier) (z w : M) :
  (parityRecoding C D).val.Evalb ![z,w] ↔
    (∃ x, z = Arithmetic.pair x 0 ∧ w = 2*x ∧ C.val.Evalb ![x]) ∨
    (∃ x, z = Arithmetic.pair x 1 ∧ w = 2*x+1 ∧ D.val.Evalb ![x]) := by simp [parityRecoding]

private theorem paired_unique {C D : Carrier} {z w w' : M}
    (h : (parityRecoding C D).val.Evalb ![z,w]) (h' : (parityRecoding C D).val.Evalb ![z,w']) : w=w' := by
  rcases (parityRecoding_eval C D z w).mp h with ⟨x,rfl,rfl,_⟩ | ⟨x,rfl,rfl,_⟩ <;>
    rcases (parityRecoding_eval C D _ w').mp h' with ⟨y,hp,rfl,_⟩ | ⟨y,hp,rfl,_⟩ <;>
    obtain ⟨rfl,tags⟩ := (pair_eq_pair_iff _ _ _ _).mp hp
  · rfl
  · exact False.elim (zero_ne_one tags)
  · exact False.elim (Arithmetic.one_ne_zero tags)
  · rfl

private theorem parity_unique {C D : Carrier} {z z' w : M}
    (h : (parityRecoding C D).val.Evalb ![z,w]) (h' : (parityRecoding C D).val.Evalb ![z',w]) : z=z' := by
  rcases (parityRecoding_eval C D z w).mp h with ⟨x,rfl,rfl,_⟩ | ⟨x,rfl,rfl,_⟩ <;>
    rcases (parityRecoding_eval C D _ _).mp h' with ⟨y,rfl,hp,_⟩ | ⟨y,rfl,hp,_⟩
  · rw [even_injective hp]
  · exact False.elim (even_ne_odd x y hp)
  · exact False.elim (even_ne_odd y x hp.symm)
  · rw [odd_injective hp]
end Arithmetic

variable (T : ArithmeticTheory) [𝗣𝗔 ⪯ T]

def parityMorphism (C D : Carrier) : GraphMorphism T (sumCarrier C D) (parityCarrier C D) where
  graph := parityRecoding C D
  support := by
    apply complete.{0} T
    intro M _ _
    let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory (U := T) inferInstance
    rw [models_iff, supportSentence_eval]
    intro z w h
    rcases (parityRecoding_eval C D z w).mp h with ⟨x,rfl,rfl,hx⟩ | ⟨x,rfl,rfl,hx⟩
    · exact ⟨(sumCarrier_eval M C D _).mpr (Or.inl ⟨x,rfl,hx⟩), (parityCarrier_eval C D _).mpr (Or.inl ⟨x,rfl,hx⟩)⟩
    · exact ⟨(sumCarrier_eval M C D _).mpr (Or.inr ⟨x,rfl,hx⟩), (parityCarrier_eval C D _).mpr (Or.inr ⟨x,rfl,hx⟩)⟩
  total := by
    apply complete.{0} T
    intro M _ _
    let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory (U := T) inferInstance
    rw [models_iff, totalSentence_eval]
    intro z hz
    rcases (sumCarrier_eval M C D z).mp hz with ⟨x,rfl,hx⟩ | ⟨x,rfl,hx⟩
    · have hw := (parityRecoding_eval C D (Arithmetic.pair x 0) (2*x)).mpr (Or.inl ⟨x,rfl,rfl,hx⟩)
      exact ⟨_,hw,fun _ h' => paired_unique h' hw⟩
    · have hw := (parityRecoding_eval C D (Arithmetic.pair x 1) (2*x+1)).mpr (Or.inr ⟨x,rfl,rfl,hx⟩)
      exact ⟨_,hw,fun _ h' => paired_unique h' hw⟩

/-- The isomorphism on arbitrary predicate carriers uses the two printed parity codes. -/
def parityIso (C D : PredicateCategory T) : @CategoryTheory.Iso (PredicateCategory T) inferInstance (sumCarrier C D) (parityCarrier C D) :=
  isoOfModelsBijective T (parityMorphism T C D) (by
    intro M _ _
    let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory (U := T) inferInstance
    constructor
    · intro x y eq
      change value T M (parityMorphism T C D) x = value T M (parityMorphism T C D) y at eq
      have h := value_graph T M (parityMorphism T C D) x
      rw [eq] at h
      exact Subtype.ext (parity_unique h (value_graph T M (parityMorphism T C D) y))
    · intro w
      obtain ⟨n,hw,hn⟩ | ⟨n,hw,hn⟩ := (parityCarrier_eval C D w.val).mp w.property
      · let x : Obj M (sumCarrier C D) := ⟨Arithmetic.pair n 0, (sumCarrier_eval M C D _).mpr (Or.inl ⟨n,rfl,hn⟩)⟩
        exact ⟨x,(value_eq_iff T M (parityMorphism T C D) x w).mpr ((parityRecoding_eval C D _ _).mpr (Or.inl ⟨n,rfl,hw,hn⟩))⟩
      · let x : Obj M (sumCarrier C D) := ⟨Arithmetic.pair n 1, (sumCarrier_eval M C D _).mpr (Or.inr ⟨n,rfl,hn⟩)⟩
        exact ⟨x,(value_eq_iff T M (parityMorphism T C D) x w).mpr ((parityRecoding_eval C D _ _).mpr (Or.inr ⟨n,rfl,hw,hn⟩))⟩)

def parityCofan (C D : PredicateCategory T) : BinaryCofan C D :=
  BinaryCofan.mk (representedArrow T (sumInl T C D) ≫ (parityIso T C D).hom)
    (representedArrow T (sumInr T C D) ≫ (parityIso T C D).hom)

/-- The recoded injections still exhibit the coproduct of the arbitrary original predicates. -/
def parityIsColimit (C D : PredicateCategory T) : IsColimit (parityCofan T C D) :=
  IsColimit.ofIsoColimit (sumIsColimit T C D) (BinaryCofan.ext (parityIso T C D) (by rfl) (by rfl))

section Values
variable (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T]
variable [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The two predicate injections have outputs exactly 2x and 2x+1. -/
theorem parity_inl (C D : PredicateCategory T) (x z : M) :
    relation T (parityCofan T C D).inl M x z ↔ C.val.Evalb ![x] ∧ z=2*x := by
  change relation T (representedArrow T (sumInl T C D) ≫ (parityIso T C D).hom) M x z ↔ _
  rw [relation_comp]
  constructor
  · rintro ⟨u,hr,hs⟩
    obtain ⟨hx,rfl⟩ := (sumInl_eval T M C D x u).mp ((relation_class T _ M _ _).mp hr)
    have h := (relation_class T (parityMorphism T C D) M _ _).mp hs
    exact ⟨hx, paired_unique h ((parityRecoding_eval C D _ _).mpr (Or.inl ⟨x,rfl,rfl,hx⟩))⟩
  · rintro ⟨hx,rfl⟩
    exact ⟨Arithmetic.pair x 0, (relation_class T _ M _ _).mpr ((sumInl_eval T M C D _ _).mpr ⟨hx,rfl⟩),
      (relation_class T (parityMorphism T C D) M _ _).mpr ((parityRecoding_eval C D _ _).mpr (Or.inl ⟨x,rfl,rfl,hx⟩))⟩

theorem parity_inr (C D : PredicateCategory T) (x z : M) :
    relation T (parityCofan T C D).inr M x z ↔ D.val.Evalb ![x] ∧ z=2*x+1 := by
  change relation T (representedArrow T (sumInr T C D) ≫ (parityIso T C D).hom) M x z ↔ _
  rw [relation_comp]
  constructor
  · rintro ⟨u,hr,hs⟩
    obtain ⟨hx,rfl⟩ := (sumInr_eval T M C D x u).mp ((relation_class T _ M _ _).mp hr)
    have h := (relation_class T (parityMorphism T C D) M _ _).mp hs
    exact ⟨hx, paired_unique h ((parityRecoding_eval C D _ _).mpr (Or.inr ⟨x,rfl,rfl,hx⟩))⟩
  · rintro ⟨hx,rfl⟩
    exact ⟨Arithmetic.pair x 1, (relation_class T _ M _ _).mpr ((sumInr_eval T M C D _ _).mpr ⟨hx,rfl⟩),
      (relation_class T (parityMorphism T C D) M _ _).mpr ((parityRecoding_eval C D _ _).mpr (Or.inr ⟨x,rfl,rfl,hx⟩))⟩
end Values

/-- Pullback predicates used for the disjoint, exhaustive partition of the source of Γ. -/
def evenFiber (F : Graph) : Carrier := .mkSigma “a. ∃ x, !F.val a (2*x)”
def oddFiber (F : Graph) : Carrier := .mkSigma “a. ∃ x, !F.val a (2*x+1)”

section Fibers
variable {T} {A C D : PredicateCategory T} (f : GraphMorphism T A (parityCarrier C D))
variable (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

omit [𝗣𝗔 ⪯ T] [M↓[ℒₒᵣ] ⊧* T] in
@[simp] theorem evenFiber_eval (x : M) : (evenFiber f.graph).val.Evalb ![x] ↔
    ∃ y : M, f.graph.val.Evalb ![x,2*y] := by simp [evenFiber]
omit [𝗣𝗔 ⪯ T] [M↓[ℒₒᵣ] ⊧* T] in
@[simp] theorem oddFiber_eval (x : M) : (oddFiber f.graph).val.Evalb ![x] ↔
    ∃ y : M, f.graph.val.Evalb ![x,2*y+1] := by simp [oddFiber]

omit [𝗣𝗔 ⪯ T] in
theorem parity_fibers_cover (x : M) : A.val.Evalb ![x] ↔
    (evenFiber f.graph).val.Evalb ![x] ∨ (oddFiber f.graph).val.Evalb ![x] := by
  rw [evenFiber_eval,oddFiber_eval]
  constructor
  · intro hx
    obtain ⟨v,hv,_⟩ := f.total_model M x hx
    rcases (parityCarrier_eval C D v).mp (f.support_model M x v hv).2 with ⟨n,rfl,_⟩ | ⟨n,rfl,_⟩
    · exact Or.inl ⟨n,hv⟩
    · exact Or.inr ⟨n,hv⟩
  · rintro (⟨v,hv⟩ | ⟨v,hv⟩) <;> exact (f.support_model M x _ hv).1

omit [𝗣𝗔 ⪯ T] in
theorem parity_fibers_disjoint (x : M) :
    ¬ ((evenFiber f.graph).val.Evalb ![x] ∧ (oddFiber f.graph).val.Evalb ![x]) := by
  rw [evenFiber_eval,oddFiber_eval]
  rintro ⟨⟨v,hv⟩,⟨w,hw⟩⟩
  exact even_ne_odd v w ((f.total_model M x (f.support_model M x _ hv).1).unique hv hw)

/-- The input-carrier coordinate of the interpreted left pullback is exactly the even predicate. -/
theorem evenFiber_iff_pullback (x : M) : (evenFiber f.graph).val.Evalb ![x] ↔
    ∃ (y w : M), f.graph.val.Evalb ![x,w] ∧ relation T (parityCofan T C D).inl M y w := by
  rw [evenFiber_eval]
  constructor
  · rintro ⟨y,hy⟩
    have hs := (parityCarrier_eval C D _).mp (f.support_model M x _ hy).2
    rcases hs with ⟨z,hz,hc⟩ | ⟨z,hz,_⟩
    · have he := even_injective hz
      exact ⟨y,_,hy,(parity_inl T M C D _ _).mpr ⟨he.symm ▸ hc,rfl⟩⟩
    · exact False.elim (even_ne_odd y z hz)
  · rintro ⟨y,w,hw,hi⟩
    obtain ⟨_,rfl⟩ := (parity_inl T M C D y w).mp hi
    exact ⟨y,hw⟩

theorem oddFiber_iff_pullback (x : M) : (oddFiber f.graph).val.Evalb ![x] ↔
    ∃ (y w : M), f.graph.val.Evalb ![x,w] ∧ relation T (parityCofan T C D).inr M y w := by
  rw [oddFiber_eval]
  constructor
  · rintro ⟨y,hy⟩
    have hs := (parityCarrier_eval C D _).mp (f.support_model M x _ hy).2
    rcases hs with ⟨z,hz,_⟩ | ⟨z,hz,hd⟩
    · exact False.elim (even_ne_odd z y hz.symm)
    · have he := odd_injective hz
      exact ⟨y,_,hy,(parity_inr T M C D _ _).mpr ⟨he.symm ▸ hd,rfl⟩⟩
  · rintro ⟨y,w,hw,hi⟩
    obtain ⟨_,rfl⟩ := (parity_inr T M C D y w).mp hi
    exact ⟨y,hw⟩
end Fibers
end CategoricalEssentialIncompleteness.V46.PredicateInterpretation
