/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46NumericalTuplesStructure

/-! # Equalizers, images and composable pairs of numerical tuples -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoricalEssentialIncompleteness.LocalConnectedness
open CategoricalEssentialIncompleteness.LocalConnectedness.EnumerableCarriers

namespace CategoricalEssentialIncompleteness.V46.NumericalTuples

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def equalizerSupport {X Y : Object} (f g : X ⟶ Y) : Set (Tuple X.dimension) :=
  {x | ∃ hx : x ∈ X.support, f.toFun ⟨x,hx⟩ = g.toFun ⟨x,hx⟩}

theorem equalizerSupport_enumerable {X Y : Object} (f g : X ⟶ Y) :
    REPred (· ∈ equalizerSupport f g) := by
  refine (REPred.comp (@Computable.encode (Tuple X.dimension) _)
    (commonValue_re (comparisonMap f).hom (comparisonMap g).hom)).of_eq ?_
  intro x
  constructor
  · rintro ⟨k,hf,hg⟩
    obtain ⟨a,ha,hfa⟩ := (comparisonMap_graph f _ _).mp hf
    obtain ⟨b,hb,hgb⟩ := (comparisonMap_graph g _ _).mp hg
    have hax : a.val = x := code_injective _ ha
    have hbx : b.val = x := code_injective _ hb
    have hx : x ∈ X.support := hax ▸ a.property
    have ha' : a = ⟨x,hx⟩ := Subtype.ext hax
    have hb' : b = ⟨x,hx⟩ := Subtype.ext hbx
    have he : f.toFun a = g.toFun b := Subtype.ext (code_injective _ (hfa.trans hgb.symm))
    exact ⟨hx,(congrArg f.toFun ha').symm.trans (he.trans (congrArg g.toFun hb'))⟩
  · rintro ⟨hx,he⟩
    let a : Point X := ⟨x,hx⟩
    refine ⟨code _ (f.toFun a).val,(comparisonMap_graph f _ _).mpr ⟨a,rfl,rfl⟩,
      (comparisonMap_graph g _ _).mpr ⟨a,rfl,?_⟩⟩
    exact congrArg (fun y : Point Y => code _ y.val) he.symm

def tupleEqualizer {X Y : Object} (f g : X ⟶ Y) : Object :=
  ⟨X.dimension,equalizerSupport f g,equalizerSupport_enumerable f g⟩

def tupleEqualizerInclusion {X Y : Object} (f g : X ⟶ Y) : tupleEqualizer f g ⟶ X where
  toFun x := ⟨x.val,x.property.choose⟩
  represented := ⟨Part.some,Partrec.some,fun _ => rfl⟩

theorem tupleEqualizer_condition {X Y : Object} (f g : X ⟶ Y) :
    tupleEqualizerInclusion f g ≫ f = tupleEqualizerInclusion f g ≫ g :=
  (map_eq_iff _ _).mpr fun x => x.property.choose_spec

def tupleEqualizerLift {X Y Z : Object} {f g : X ⟶ Y} (h : Z ⟶ X) (he : h ≫ f = h ≫ g) :
    Z ⟶ tupleEqualizer f g where
  toFun z := ⟨(h.toFun z).val,(h.toFun z).property,(map_eq_iff _ _).mp he z⟩
  represented := h.represented

def tupleEqualizerIsLimit {X Y : Object} (f g : X ⟶ Y) :
    IsLimit (Limits.Fork.ofι (tupleEqualizerInclusion f g) (tupleEqualizer_condition f g)) :=
  Limits.Fork.IsLimit.mk _ (fun s => tupleEqualizerLift s.ι s.condition)
    (fun _ => (map_eq_iff _ _).mpr fun _ => rfl)
    (fun _ _ hm => (map_eq_iff _ _).mpr fun z => Subtype.ext (congrArg (fun t : Point X => t.val)
      ((map_eq_iff _ _).mp hm z)))

def imageSupport {X Y : Object} (f : X ⟶ Y) : Set (Tuple Y.dimension) :=
  {y | ∃ x : Point X, (f.toFun x).val = y}

theorem imageSupport_enumerable {X Y : Object} (f : X ⟶ Y) :
    REPred (· ∈ imageSupport f) := by
  let graph := ClassicalRecursion.partrec_graph_enumerable (val_partrec (comparisonMap f).hom)
  refine (REPred.comp
    (((@Computable.encode (Tuple Y.dimension) _).comp Computable.fst).pair
      (@Computable.snd (Tuple Y.dimension) ℕ _ _)) graph).projection.of_eq ?_
  intro y
  constructor
  · rintro ⟨n,hy⟩
    obtain ⟨x,_,hxy⟩ := (comparisonMap_graph f n (code _ y)).mp hy
    exact ⟨x,code_injective _ hxy⟩
  · rintro ⟨x,rfl⟩
    exact ⟨code _ x.val,(comparisonMap_graph f _ _).mpr ⟨x,rfl,rfl⟩⟩

def tupleImage {X Y : Object} (f : X ⟶ Y) : Object :=
  ⟨Y.dimension,imageSupport f,imageSupport_enumerable f⟩

def tupleImageQuotient {X Y : Object} (f : X ⟶ Y) : X ⟶ tupleImage f where
  toFun x := ⟨(f.toFun x).val,x,rfl⟩
  represented := f.represented

def tupleImageInclusion {X Y : Object} (f : X ⟶ Y) : tupleImage f ⟶ Y where
  toFun y := ⟨y.val, by obtain ⟨x,h⟩ := y.property; exact h ▸ (f.toFun x).property⟩
  represented := ⟨Part.some,Partrec.some,fun _ => rfl⟩

theorem tupleImage_factor {X Y : Object} (f : X ⟶ Y) :
    tupleImageQuotient f ≫ tupleImageInclusion f = f :=
  (map_eq_iff _ _).mpr fun _ => rfl

instance tupleImageInclusion_mono {X Y : Object} (f : X ⟶ Y) : Mono (tupleImageInclusion f) where
  right_cancellation _ _ he := (map_eq_iff _ _).mpr fun z => Subtype.ext
    (congrArg (fun t : Point Y => t.val) ((map_eq_iff _ _).mp he z))

theorem split_of_surjective {X Y : Object} (q : X ⟶ Y) (hq : Function.Surjective q.toFun) :
    IsSplitEpi q := by
  have hy : Surjective (comparisonMap q).hom := by
    intro y h
    let v := (pointEquiv Y).symm ⟨y,h⟩
    obtain ⟨x,hx⟩ := hq v
    refine ⟨code X.dimension x.val,(comparisonMap_graph q _ _).mpr ⟨x,rfl,?_⟩⟩
    exact (congrArg (fun w : Point Y => code _ w.val) hx).trans (pointEquiv_symm_code _ _)
  let : IsSplitEpi (comparison.map q) := isSplitEpi_of_surjective _ hy
  exact IsSplitEpi.mk' ⟨comparison.preimage (section_ (comparison.map q)),
    comparison.map_injective (by simp)⟩

instance tupleImageQuotient_splitEpi {X Y : Object} (f : X ⟶ Y) : IsSplitEpi (tupleImageQuotient f) :=
  split_of_surjective _ (fun y => by
    obtain ⟨x,h⟩ := y.property
    exact ⟨x,Subtype.ext h⟩)

def tupleImageFactorization {X Y : Object} (f : X ⟶ Y) : StrongEpiMonoFactorisation f where
  I := tupleImage f
  m := tupleImageInclusion f
  e := tupleImageQuotient f
  fac := tupleImage_factor f

noncomputable def tupleImageIsImage {X Y : Object} (f : X ⟶ Y) :
    IsImage (tupleImageFactorization f).toMonoFactorisation :=
  (tupleImageFactorization f).toMonoIsImage

noncomputable section

/-- A morphism constant on fibers has the prescribed unique factor through a surjection. -/
theorem factors_on_fibers {X Y Z : Object} (q : X ⟶ Y)
    (hq : Function.Surjective q.toFun) (h : X ⟶ Z)
    (hc : ∀ a b : Point X, q.toFun a = q.toFun b → h.toFun a = h.toFun b) :
    ∃! k : Y ⟶ Z, q ≫ k = h := by
  let : IsSplitEpi q := split_of_surjective q hq
  let s := section_ q
  have hs : s ≫ q = 𝟙 Y := IsSplitEpi.id q
  have he : q ≫ s ≫ h = h := (map_eq_iff _ _).mpr fun x =>
    hc (s.toFun (q.toFun x)) x ((map_eq_iff _ _).mp hs (q.toFun x))
  exact ⟨s ≫ h,he,fun k hk => (cancel_epi q).mp (hk.trans he.symm)⟩

/-- The pullback used for composing the two domain spans has numerical dimension two. -/
def composablePairs {X Y Z : Carrier} (f : X ⟶ Y) (g : Y ⟶ Z) : Object where
  dimension := 2
  support := {p : ℕ × ℕ | p.2 ∈ val f p.1 ∧ (val g p.2).Dom}
  enumerable := (REPred.comp (Computable.snd.pair Computable.fst)
    (ClassicalRecursion.partrec_graph_enumerable (val_partrec f))).and
      (REPred.comp Computable.snd (val_partrec g).dom_re)

def compositeDomain {X Y Z : Carrier} (f : X ⟶ Y) (g : Y ⟶ Z) : Object :=
  ⟨1,{n | (val (f ≫ g) n).Dom},(val_partrec (f ≫ g)).dom_re⟩

theorem compositeDomain_iff {X Y Z : Carrier} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    n ∈ (compositeDomain f g).support ↔ ∃ w, w ∈ val f n ∧ (val g w).Dom := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := Part.dom_iff_mem.mp h
    obtain ⟨w,hw,hg⟩ := (mem_val_comp f g n k).mp hk
    exact ⟨w,hw,Part.dom_iff_mem.mpr ⟨k,hg⟩⟩
  · rintro ⟨w,hw,hg⟩
    obtain ⟨k,hk⟩ := Part.dom_iff_mem.mp hg
    exact Part.dom_iff_mem.mpr ⟨k,(mem_val_comp f g n k).mpr ⟨w,hw,hk⟩⟩

def domainProjection {X Y Z : Carrier} (f : X ⟶ Y) (g : Y ⟶ Z) :
    composablePairs f g ⟶ compositeDomain f g where
  toFun p := ⟨p.val.1,(compositeDomain_iff _ _ _).mpr ⟨p.val.2,p.property⟩⟩
  represented := ⟨_,@Computable.fst ℕ ℕ _ _,fun _ => rfl⟩

def domainGraph {X Y Z : Carrier} (f : X ⟶ Y) (g : Y ⟶ Z) :
    compositeDomain f g ⟶ composablePairs f g where
  toFun n := ⟨(n.val,((compositeDomain_iff _ _ _).mp n.property).choose),
    ((compositeDomain_iff _ _ _).mp n.property).choose_spec⟩
  represented := by
    refine ⟨fun n => (val f n).map (fun w => (n,w)),
      (val_partrec f).map (@Computable.id (ℕ × ℕ) _).to₂, ?_⟩
    intro n
    let hs := (compositeDomain_iff f g n.val).mp n.property
    change (val f n.val).map (fun w => (n.val,w)) = Part.some (n.val,hs.choose)
    exact Part.eq_some_iff.mpr (Part.mem_map (fun w => (n.val,w)) hs.choose_spec.1)

def domainGraphIso {X Y Z : Carrier} (f : X ⟶ Y) (g : Y ⟶ Z) :
    composablePairs f g ≅ compositeDomain f g where
  hom := domainProjection f g
  inv := domainGraph f g
  hom_inv_id := by
    apply (map_eq_iff _ _).mpr
    intro p
    apply Subtype.ext
    change ((domainGraph f g).toFun ((domainProjection f g).toFun p)).val = p.val
    apply Prod.ext
    · rfl
    · exact Part.mem_unique ((domainGraph f g).toFun ((domainProjection f g).toFun p)).property.1 p.property.1
  inv_hom_id := by
    apply (map_eq_iff _ _).mpr
    intro n
    apply Subtype.ext
    rfl

/-- The graph isomorphism commutes with the output leg as well as the input projection. -/
theorem composablePairs_value {X Y Z : Carrier} (f : X ⟶ Y) (g : Y ⟶ Z)
    (p : Point (composablePairs f g)) (w : ℕ) :
    w ∈ val (f ≫ g) p.val.1 ↔ w ∈ val g p.val.2 := by
  rw [mem_val_comp]
  constructor
  · rintro ⟨y,hy,h⟩
    exact (Part.mem_unique hy p.property.1) ▸ h
  · intro h
    exact ⟨p.val.2,p.property.1,h⟩

end
end CategoricalEssentialIncompleteness.V46.NumericalTuples
