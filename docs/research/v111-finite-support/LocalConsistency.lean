module
public import CategoricalEssentialIncompleteness.V46SubobjectImagePresentations
public import CategoricalEssentialIncompleteness.SubobjectPredicates
public import CategoricalEssentialIncompleteness.TwoBoolean

@[expose] public section
noncomputable section
universe v u
open CategoryTheory CategoryTheory.Limits CategoricalEssentialIncompleteness
namespace FiniteSupportInvestigation
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]

/-- Every generalized pair of opposing derivations has initial parameter object. -/
theorem image_consistent_of_opposing_pairs {P S : D} (c : P ⟶ S) (ν : S ⟶ S)
    (exclude : ∀ {W : D} (p q : W ⟶ P), p ≫ c ≫ ν = q ≫ c → Nonempty (W ⟶ ⊥_ D)) :
    imageSubobject c ⊓ (Subobject.pullback ν).obj (imageSubobject c) = ⊥ := by
  let k := pullback.fst (c ≫ ν) c
  let r := pullback.snd (c ≫ ν) c
  obtain ⟨z⟩ := exclude k r (by exact pullback.condition)
  have hk : imageSubobject k = (⊥ : Subobject P) := by
    apply bot_unique
    rw [Subobject.bot_eq_initial_to]
    apply imageSubobject_le_mk _ _ z
    exact (initialIsInitial.ofStrict z).hom_ext _ _
  have hp : (Subobject.pullback c).obj ((Subobject.pullback ν).obj (imageSubobject c)) = ⊥ := by
    rw [← Subobject.pullback_comp]
    rw [← SubobjectPredicates.image_pullback (IsPullback.of_hasPullback (c ≫ ν) c)]
    exact hk
  have ht : (Subobject.«exists» c).obj ⊤ = imageSubobject c := by
    rw [V46.SubobjectImagePresentations.exists_eq_image, imageSubobject_iso_comp]
  rw [← ht, ← Regular.exists_inf_pullback_eq_exists_inf c ⊤]
  rw [top_inf_eq, ht, hp]
  exact (Subobject.existsPullbackAdj c).gc.l_bot

/-- A parameter can be chosen for the two proofs together. Truth and negation are
equations of morphisms for generalized elements of every source object. -/
theorem image_consistent_of_joint_valuation {P S L : D} (c : P ⟶ S) (ν : S ⟶ S)
    (joint : P ⨯ P ⟶ L) (v : L ⨯ S ⟶ Two D)
    (neg : ∀ {W : D} (l : W ⟶ L) (s : W ⟶ S),
      prod.lift l (s ≫ ν) ≫ v = Two.unary Bool.not (prod.lift l s ≫ v))
    (left : prod.lift joint (prod.fst ≫ c) ≫ v = Two.constant (P ⨯ P) true)
    (right : prod.lift joint (prod.snd ≫ c) ≫ v = Two.constant (P ⨯ P) true) :
    imageSubobject c ⊓ (Subobject.pullback ν).obj (imageSubobject c) = ⊥ := by
  apply image_consistent_of_opposing_pairs c ν
  intro W p q h
  let k := prod.lift p q
  have transport (s : P ⨯ P ⟶ S)
      (hv : prod.lift joint s ≫ v = Two.constant _ true) :
      prod.lift (k ≫ joint) (k ≫ s) ≫ v = Two.constant W true := by
    rw [← prod.comp_lift, Category.assoc, hv]
    simp
  have hl := transport _ left
  have hr := transport _ right
  simp only [k, prod.lift_fst_assoc, prod.lift_snd_assoc] at hl hr
  have hf : Two.constant W false = Two.constant W true := by
    calc
      Two.constant W false = Two.unary Bool.not (prod.lift (k ≫ joint) (p ≫ c) ≫ v) := by
        rw [hl, Two.unary_constant]
        rfl
      _ = prod.lift (k ≫ joint) ((p ≫ c) ≫ ν) ≫ v := (neg _ _).symm
      _ = Two.constant W true := by rw [Category.assoc, h]; exact hr
  exact ⟨(FinitaryExtensive.isPullback_initial_to_binaryCofan
    (coprodIsCoprod (⊤_ D) (⊤_ D))).lift (terminal.from W) (terminal.from W) hf⟩

/-- Proofs and their common valuation may be chosen only after a regular cover.
An opposing pair has the same input parameter on both sides. -/
theorem image_consistent_of_local_valuations {P S L : D} (c : P ⟶ S) (ν : S ⟶ S)
    (v : L ⨯ S ⟶ Two D)
    (neg : ∀ {W : D} (l : W ⟶ L) (s : W ⟶ S),
      prod.lift l (s ≫ ν) ≫ v = Two.unary Bool.not (prod.lift l s ≫ v))
    (common : ∀ {W : D} (p q : W ⟶ P),
      ∃ (Z : D) (e : Z ⟶ W) (_ : IsRegularEpi e) (l : Z ⟶ L),
        prod.lift l (e ≫ p ≫ c) ≫ v = Two.constant Z true ∧
        prod.lift l (e ≫ q ≫ c) ≫ v = Two.constant Z true) :
    imageSubobject c ⊓ (Subobject.pullback ν).obj (imageSubobject c) = ⊥ := by
  apply image_consistent_of_opposing_pairs c ν
  intro W p q h
  obtain ⟨Z, e, he, l, hl, hr⟩ := common p q
  have hf : Two.constant Z false = Two.constant Z true := by
    calc
      Two.constant Z false = Two.unary Bool.not (prod.lift l (e ≫ p ≫ c) ≫ v) := by
        rw [hl, Two.unary_constant]
        rfl
      _ = prod.lift l ((e ≫ p ≫ c) ≫ ν) ≫ v := (neg _ _).symm
      _ = Two.constant Z true := by simp only [Category.assoc, h, hr]
  let z : Z ⟶ ⊥_ D := (FinitaryExtensive.isPullback_initial_to_binaryCofan
    (coprodIsCoprod (⊤_ D) (⊤_ D))).lift (terminal.from Z) (terminal.from Z) hf
  have hz : IsInitial Z := initialIsInitial.ofStrict z
  have sq : CommSq z e (initial.to W) (𝟙 W) := ⟨hz.hom_ext _ _⟩
  exact ⟨sq.lift⟩

#print axioms image_consistent_of_local_valuations
#print axioms image_consistent_of_joint_valuation
end FiniteSupportInvestigation
