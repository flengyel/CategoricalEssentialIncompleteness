/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46PredicateParityCoproduct

/-! # Pullbacks and the partition isomorphism for the parity coproduct -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch FailureOfComposition.ConcreteEvaluator
open CategoricalEssentialIncompleteness.V46.SyntacticPredicates
namespace CategoricalEssentialIncompleteness.V46.PredicateInterpretation

variable (T : ArithmeticTheory) [𝗣𝗔 ⪯ T]

private theorem entails_inclusion {C D : PredicateCategory T}
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] (x : M),
      C.val.Evalb ![x] → D.val.Evalb ![x]) : T ⊢ inclusionSentence C D := by
  apply complete.{0} T
  intro M _ _
  rw [models_iff,inclusionSentence_eval]
  exact h M

private theorem comp_inclusion_relation {A B C : PredicateCategory T}
    (h : T ⊢ inclusionSentence A B) (k : T ⊢ inclusionSentence B C)
    (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] (x y : M) :
    relation T (representedArrow T (GraphMorphism.inclusion h) ≫
      representedArrow T (GraphMorphism.inclusion k)) M x y ↔ A.val.Evalb ![x] ∧ y=x := by
  rw [relation_comp]
  simp only [relation_class]
  change (∃ z : M, (GraphMorphism.identityGraph A).val.Evalb ![x,z] ∧
    (GraphMorphism.identityGraph B).val.Evalb ![z,y]) ↔ _
  simp only [GraphMorphism.identityGraph_eval]
  constructor
  · rintro ⟨_,⟨hx,rfl⟩,_,rfl⟩
    exact ⟨hx,rfl⟩
  · rintro ⟨hx,hy⟩
    exact ⟨x,⟨hx,rfl⟩,inclusion_model T h M x hx,hy⟩

private def isoOfPredicateIff {C D : PredicateCategory T}
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] (x : M),
      C.val.Evalb ![x] ↔ D.val.Evalb ![x]) : C ≅ D where
  hom := representedArrow T (GraphMorphism.inclusion
    (entails_inclusion T fun M _ _ x => (h M x).mp))
  inv := representedArrow T (GraphMorphism.inclusion
    (entails_inclusion T fun M _ _ x => (h M x).mpr))
  hom_inv_id := by
    apply hom_ext T
    intro M _ _ x y
    rw [comp_inclusion_relation,relation_id]
  inv_hom_id := by
    apply hom_ext T
    intro M _ _ x y
    rw [comp_inclusion_relation,relation_id]

private theorem inverseImage_model {A B C : PredicateCategory T} (f : A ⟶ C) (i : B ⟶ C)
    (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] (a : M) :
    (imageCarrier (chosenGraph T (pullback.fst f i)).graph).val.Evalb ![a] ↔
      ∃ b c : M, relation T f M a c ∧ relation T i M b c := by
  rw [imageCarrier_eval]
  simp only [chosenGraph_eval]
  constructor
  · rintro ⟨p,hp⟩
    let w : Obj M (pullback (C := PredicateCategory T) f i) := ⟨p,(relation_support T _ M _ _ hp).1⟩
    let x : Obj M A := ⟨a,(relation_support T _ M _ _ hp).2⟩
    let y := (functor T M).map (pullback.snd f i) w
    let z := (functor T M).map f x
    have hw : (functor T M).map (pullback.fst f i) w = x :=
      (map_eq_iff_relation T M _ w x).mpr hp
    have eq := congrArg (fun k => (functor T M).map k w) (pullback.condition (f := f) (g := i))
    rw [Functor.map_comp_apply,Functor.map_comp_apply,hw] at eq
    exact ⟨y.val,z.val,(map_eq_iff_relation T M f x z).mp rfl,
      (map_eq_iff_relation T M i y z).mp eq.symm⟩
  · rintro ⟨b,c,hf,hi⟩
    let x : Obj M A := ⟨a,(relation_support T _ M _ _ hf).1⟩
    let y : Obj M B := ⟨b,(relation_support T _ M _ _ hi).1⟩
    let z : Obj M C := ⟨c,(relation_support T _ M _ _ hf).2⟩
    have hx : (functor T M).map f x = z := (map_eq_iff_relation T M _ x z).mpr hf
    have hy : (functor T M).map i y = z := (map_eq_iff_relation T M _ y z).mpr hi
    obtain ⟨w,hw,_⟩ := Types.exists_of_isPullback
      ((IsPullback.of_hasPullback f i).map (functor T M)) x y (hx.trans hy.symm)
    exact ⟨w.val,(map_eq_iff_relation T M _ w x).mp hw⟩

/-- A predicate recognizing the pullback points is its carrier over A when i is mono. -/
private theorem inverseImage_iso {A B C : PredicateCategory T} (f : A ⟶ C) (i : B ⟶ C)
    [Mono i] (P : PredicateCategory T)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] (a : M),
      P.val.Evalb ![a] ↔ ∃ b c : M, relation T f M a c ∧ relation T i M b c) :
    ∃ (inc : T ⊢ inclusionSentence P A) (e : pullback f i ≅ P),
      e.hom ≫ representedArrow T (GraphMorphism.inclusion inc) = pullback.fst f i := by
  let p := pullback.fst f i
  let q := chosenGraph T p
  let : Mono (representedArrow T q) := by
    change Mono (representedArrow T (chosenGraph T (pullback.fst f i)))
    rw [chosenGraph_class]
    infer_instance
  obtain ⟨e,he⟩ := represented_mono_image_iso T q
  have hQ : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] (x : M),
      (imageCarrier q.graph).val.Evalb ![x] ↔ P.val.Evalb ![x] := by
    intro M _ _ x
    exact (inverseImage_model T f i M x).trans (h M x).symm
  have hP : T ⊢ inclusionSentence P A := by
    apply entails_inclusion
    intro M _ _ x hx
    obtain ⟨b,c,hf,_⟩ := (h M x).mp hx
    exact (relation_support T _ M _ _ hf).1
  let d := isoOfPredicateIff T hQ
  refine ⟨hP,e ≪≫ d,?_⟩
  have hd : d.hom ≫ representedArrow T (GraphMorphism.inclusion hP) =
      representedArrow T (GraphMorphism.inclusion q.imageInclusionProof) := by
    apply hom_ext T
    intro M _ _ x y
    change relation T (representedArrow T (GraphMorphism.inclusion _) ≫
      representedArrow T (GraphMorphism.inclusion hP)) M x y ↔ _
    rw [comp_inclusion_relation,relation_class]
    exact (GraphMorphism.identityGraph_eval (imageCarrier q.graph) x y).symm
  change (e.hom ≫ d.hom) ≫ _ = p
  rw [Category.assoc,hd,he]
  exact chosenGraph_class T p

local instance parityLeftMono (C D : PredicateCategory T) : Mono (parityCofan T C D).inl := by
  let e := (parityIsColimit T C D).coconePointUniqueUpToIso (coprodIsCoprod C D)
  have hi : (parityCofan T C D).inl ≫ e.hom = (coprod.inl : C ⟶ C ⨿ D) :=
    (parityIsColimit T C D).comp_coconePointUniqueUpToIso_hom (coprodIsCoprod C D) ⟨WalkingPair.left⟩
  exact mono_of_mono_fac hi

local instance parityRightMono (C D : PredicateCategory T) : Mono (parityCofan T C D).inr := by
  let e := (parityIsColimit T C D).coconePointUniqueUpToIso (coprodIsCoprod C D)
  have hi : (parityCofan T C D).inr ≫ e.hom = (coprod.inr : D ⟶ C ⨿ D) :=
    (parityIsColimit T C D).comp_coconePointUniqueUpToIso_hom (coprodIsCoprod C D) ⟨WalkingPair.right⟩
  exact mono_of_mono_fac hi

variable {A C D : PredicateCategory T} (f : GraphMorphism T A (parityCarrier C D))

/-- The left pullback is the even predicate over A. -/
theorem evenPullback_inclusion :
    ∃ (inc : T ⊢ inclusionSentence (evenFiber f.graph) A)
      (e : pullback (representedArrow T f) (parityCofan T C D).inl ≅
        (evenFiber f.graph : PredicateCategory T)),
      e.hom ≫ representedArrow T (GraphMorphism.inclusion inc) =
        pullback.fst (representedArrow T f) (parityCofan T C D).inl := by
  apply inverseImage_iso
  intro M _ _ x
  let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory (U := T) inferInstance
  simpa only [relation_class] using evenFiber_iff_pullback f M x

/-- The right pullback is the odd predicate over A. -/
theorem oddPullback_inclusion :
    ∃ (inc : T ⊢ inclusionSentence (oddFiber f.graph) A)
      (e : pullback (representedArrow T f) (parityCofan T C D).inr ≅
        (oddFiber f.graph : PredicateCategory T)),
      e.hom ≫ representedArrow T (GraphMorphism.inclusion inc) =
        pullback.fst (representedArrow T f) (parityCofan T C D).inr := by
  apply inverseImage_iso
  intro M _ _ x
  let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory (U := T) inferInstance
  simpa only [relation_class] using oddFiber_iff_pullback f M x

/-- The inverse of the copair of the two fibre inclusions takes a to its unique tagged copy. -/
def partitionGraph (F : Graph) : Graph := .mkSigma
  “a z. (!(evenFiber F).val a ∧ z = 2*a) ∨ (!(oddFiber F).val a ∧ z = 2*a+1)”

@[simp] theorem partitionGraph_eval (F : Graph)
    (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (a z : M) :
    (partitionGraph F).val.Evalb ![a,z] ↔
      ((evenFiber F).val.Evalb ![a] ∧ z=2*a) ∨ ((oddFiber F).val.Evalb ![a] ∧ z=2*a+1) := by
  simp [partitionGraph]

def partitionMorphism : GraphMorphism T A (parityCarrier (evenFiber f.graph) (oddFiber f.graph)) where
  graph := partitionGraph f.graph
  support := by
    apply complete.{0} T
    intro M _ _
    let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory (U := T) inferInstance
    rw [models_iff,supportSentence_eval]
    intro a z h
    rcases (partitionGraph_eval _ M a z).mp h with ⟨ha,rfl⟩ | ⟨ha,rfl⟩
    · exact ⟨(parity_fibers_cover f M a).mpr (Or.inl ha),(parityCarrier_eval _ _ _).mpr (Or.inl ⟨a,rfl,ha⟩)⟩
    · exact ⟨(parity_fibers_cover f M a).mpr (Or.inr ha),(parityCarrier_eval _ _ _).mpr (Or.inr ⟨a,rfl,ha⟩)⟩
  total := by
    apply complete.{0} T
    intro M _ _
    let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory (U := T) inferInstance
    rw [models_iff,totalSentence_eval]
    intro a h
    rcases (parity_fibers_cover f M a).mp h with h | h
    · refine ⟨2*a,(partitionGraph_eval _ M _ _).mpr (Or.inl ⟨h,rfl⟩),?_⟩
      intro z hz
      rcases (partitionGraph_eval _ M _ _).mp hz with ⟨_,he⟩ | ⟨ho,_⟩
      · exact he
      · exact False.elim (parity_fibers_disjoint f M a ⟨h,ho⟩)
    · refine ⟨2*a+1,(partitionGraph_eval _ M _ _).mpr (Or.inr ⟨h,rfl⟩),?_⟩
      intro z hz
      rcases (partitionGraph_eval _ M _ _).mp hz with ⟨he,_⟩ | ⟨_,ho⟩
      · exact False.elim (parity_fibers_disjoint f M a ⟨he,h⟩)
      · exact ho

theorem partition_bijective
    (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] :
    Function.Bijective ((functor T M).map (representedArrow T (partitionMorphism T f))) := by
  let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory (U := T) inferInstance
  constructor
  · intro x y h
    let z := (functor T M).map (representedArrow T (partitionMorphism T f)) x
    have hx : (partitionGraph f.graph).val.Evalb ![x.val,z.val] :=
      (map_class_eq_iff T M (partitionMorphism T f) _ _).mp rfl
    have hy : (partitionGraph f.graph).val.Evalb ![y.val,z.val] :=
      (map_class_eq_iff T M (partitionMorphism T f) _ _).mp h.symm
    have divx : z.val/2=x.val := by
      rcases (partitionGraph_eval _ M _ _).mp hx with ⟨_,e⟩ | ⟨_,e⟩ <;> rw [e] <;> simp
    have divy : z.val/2=y.val := by
      rcases (partitionGraph_eval _ M _ _).mp hy with ⟨_,e⟩ | ⟨_,e⟩ <;> rw [e] <;> simp
    exact Subtype.ext (divx.symm.trans divy)
  · intro z
    rcases (parityCarrier_eval _ _ _).mp z.property with ⟨a,he,ha⟩ | ⟨a,he,ha⟩
    · let x : Obj M A := ⟨a,(parity_fibers_cover f M a).mpr (Or.inl ha)⟩
      exact ⟨x,(map_class_eq_iff T M (partitionMorphism T f) x z).mpr
        ((partitionGraph_eval _ M _ _).mpr (Or.inl ⟨ha,he⟩))⟩
    · let x : Obj M A := ⟨a,(parity_fibers_cover f M a).mpr (Or.inr ha)⟩
      exact ⟨x,(map_class_eq_iff T M (partitionMorphism T f) x z).mpr
        ((partitionGraph_eval _ M _ _).mpr (Or.inr ⟨ha,he⟩))⟩

/-- Forgetting the tags gives an isomorphism from the parity coproduct of the fibres to A. -/
def partitionIso : @CategoryTheory.Iso (PredicateCategory T) (predicateCategory T)
    (parityCarrier (evenFiber f.graph) (oddFiber f.graph)) A :=
  (isoOfModelsBijective T (partitionMorphism T f) (partition_bijective T f)).symm

theorem partition_inverse_graph (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (a z : M) :
    relation T (partitionIso T f).inv M a z ↔
      ((evenFiber f.graph).val.Evalb ![a] ∧ z=2*a) ∨
      ((oddFiber f.graph).val.Evalb ![a] ∧ z=2*a+1) :=
  (relation_class T (partitionMorphism T f) M a z).trans (partitionGraph_eval _ M a z)

theorem partition_forward_graph (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (z a : M) :
    relation T (partitionIso T f).hom M z a ↔
      ((evenFiber f.graph).val.Evalb ![a] ∧ z=2*a) ∨
      ((oddFiber f.graph).val.Evalb ![a] ∧ z=2*a+1) := by
  change relation T (representedArrow T (converseOfModelsBijective T (partitionMorphism T f)
    (partition_bijective T f))) M z a ↔ _
  rw [relation_class,converseOfModelsBijective_eval]
  exact partitionGraph_eval _ M a z

/-- The forward map takes the left summand to its inclusion in A. -/
theorem partition_inl (h : T ⊢ inclusionSentence (evenFiber f.graph) A) :
    (parityCofan T (evenFiber f.graph) (oddFiber f.graph)).inl ≫ (partitionIso T f).hom =
      representedArrow T (GraphMorphism.inclusion h) := by
  apply hom_ext T
  intro M _ _ x y
  let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory (U := T) inferInstance
  rw [relation_comp,relation_class]
  change (∃ z : M, relation T _ M x z ∧ relation T _ M z y) ↔
    (GraphMorphism.identityGraph (evenFiber f.graph)).val.Evalb ![x,y]
  rw [GraphMorphism.identityGraph_eval]
  constructor
  · rintro ⟨z,hz,hy⟩
    obtain ⟨hx,rfl⟩ := (parity_inl T M _ _ _ _).mp hz
    rcases (partition_forward_graph T f M _ _).mp hy with ⟨_,e⟩ | ⟨_,e⟩
    · have eq := congrArg (fun t : M => t/2) e
      exact ⟨hx,(by simpa using eq : x=y).symm⟩
    · have eq := congrArg (fun t : M => t%2) e
      simp at eq
  · intro he
    obtain ⟨hx,hy⟩ := he
    rw [hy]
    exact ⟨2*x,(parity_inl T M _ _ _ _).mpr ⟨hx,rfl⟩,
      (partition_forward_graph T f M _ _).mpr (Or.inl ⟨hx,rfl⟩)⟩

/-- The forward map takes the right summand to its inclusion in A. -/
theorem partition_inr (h : T ⊢ inclusionSentence (oddFiber f.graph) A) :
    (parityCofan T (evenFiber f.graph) (oddFiber f.graph)).inr ≫ (partitionIso T f).hom =
      representedArrow T (GraphMorphism.inclusion h) := by
  apply hom_ext T
  intro M _ _ x y
  let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory (U := T) inferInstance
  rw [relation_comp,relation_class]
  change (∃ z : M, relation T _ M x z ∧ relation T _ M z y) ↔
    (GraphMorphism.identityGraph (oddFiber f.graph)).val.Evalb ![x,y]
  rw [GraphMorphism.identityGraph_eval]
  constructor
  · rintro ⟨z,hz,hy⟩
    obtain ⟨hx,rfl⟩ := (parity_inr T M _ _ _ _).mp hz
    rcases (partition_forward_graph T f M _ _).mp hy with ⟨_,e⟩ | ⟨_,e⟩
    · have eq := congrArg (fun t : M => t%2) e
      simp at eq
    · have eq := congrArg (fun t : M => t/2) e
      exact ⟨hx,(by simpa using eq : x=y).symm⟩
  · intro he
    obtain ⟨hx,hy⟩ := he
    rw [hy]
    exact ⟨2*x+1,(parity_inr T M _ _ _ _).mpr ⟨hx,rfl⟩,
      (partition_forward_graph T f M _ _).mpr (Or.inr ⟨hx,rfl⟩)⟩

end CategoricalEssentialIncompleteness.V46.PredicateInterpretation
