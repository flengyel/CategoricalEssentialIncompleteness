/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46CategoricalSyntax
public import CategoricalEssentialIncompleteness.V46Inference
public import CategoricalEssentialIncompleteness.V46RegularSlices
public import CategoricalEssentialIncompleteness.V46SequentialInitialAlgebra
public import CategoricalEssentialIncompleteness.V46SequentialSliceColimits

/-! # Sequential colimits of the syntax, list and inference constructors

Assume that the sequential-colimit functor preserves finite limits. Binary products and incidence pullbacks
therefore preserve sequential colimits, and finite coproducts commute with them. Applying the
initial-chain construction gives the manuscript's algebras in every parameter slice.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits

namespace CategoricalEssentialIncompleteness.V46.SequentialSyntaxRules

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

private def pairDiagram (F G : C ⥤ D) : C ⥤ Discrete WalkingPair ⥤ D where
  obj X := pair (F.obj X) (G.obj X)
  map f := mapPair (F.map f) (G.map f)
  map_id X := by ext ⟨j⟩; cases j <;> simp
  map_comp f g := by ext ⟨j⟩; cases j <;> simp

private theorem pairDiagram_preserves (F G : C ⥤ D) [PreservesColimitsOfShape ℕ F]
    [PreservesColimitsOfShape ℕ G] : PreservesColimitsOfShape ℕ (pairDiagram F G) := by
  apply preservesColimitsOfShape_of_evaluation
  rintro ⟨_ | _⟩
  · exact ‹PreservesColimitsOfShape ℕ F›
  · exact ‹PreservesColimitsOfShape ℕ G›

private theorem product_preserves [HasBinaryProducts D]
    [PreservesColimitsOfShape ℕ (lim (J := Discrete WalkingPair) (C := D))]
    (F G : C ⥤ D) [PreservesColimitsOfShape ℕ F] [PreservesColimitsOfShape ℕ G] :
    PreservesColimitsOfShape ℕ (pairDiagram F G ⋙ lim) := by
  let := pairDiagram_preserves F G
  infer_instance

private theorem sum_preserves [HasBinaryCoproducts D]
    (F G : C ⥤ D) [PreservesColimitsOfShape ℕ F] [PreservesColimitsOfShape ℕ G] :
    PreservesColimitsOfShape ℕ (pairDiagram F G ⋙ colim) := by
  let := pairDiagram_preserves F G
  infer_instance

private def componentCocone (K : ℕ ⥤ D × D)
    (x : Cocone (K ⋙ CategoryTheory.Prod.fst D D))
    (y : Cocone (K ⋙ CategoryTheory.Prod.snd D D)) : Cocone K where
  pt := (x.pt, y.pt)
  ι.app j := CategoryTheory.Prod.mkHom (x.ι.app j) (y.ι.app j)
  ι.naturality i j f := CategoryTheory.Prod.hom_ext
    (by simpa using x.w f) (by simpa using y.w f)

private def componentIsColimit {K : ℕ ⥤ D × D} (c : Cocone K)
    (hx : IsColimit ((CategoryTheory.Prod.fst D D).mapCocone c))
    (hy : IsColimit ((CategoryTheory.Prod.snd D D).mapCocone c)) : IsColimit c where
  desc s := CategoryTheory.Prod.mkHom
    (hx.desc ((CategoryTheory.Prod.fst D D).mapCocone s))
    (hy.desc ((CategoryTheory.Prod.snd D D).mapCocone s))
  fac _ j := CategoryTheory.Prod.hom_ext (hx.fac _ j) (hy.fac _ j)
  uniq s f h := CategoryTheory.Prod.hom_ext
    (hx.uniq ((CategoryTheory.Prod.fst D D).mapCocone s) f.1 (fun j ↦ congrArg (·.1) (h j)))
    (hy.uniq ((CategoryTheory.Prod.snd D D).mapCocone s) f.2 (fun j ↦ congrArg (·.2) (h j)))

private def productColimitCocone [HasColimitsOfShape ℕ D] (K : ℕ ⥤ D × D) : ColimitCocone K where
  cocone := componentCocone K (colimit.cocone _) (colimit.cocone _)
  isColimit := componentIsColimit _ (colimit.isColimit _) (colimit.isColimit _)

/-- Sequential colimits of term/formula pairs are computed in each sort. -/
theorem twoSorts_haveSequential [HasColimitsOfShape ℕ D] : HasColimitsOfShape ℕ (D × D) :=
  ⟨fun K ↦ ⟨⟨productColimitCocone K⟩⟩⟩

/-- A pair of initial objects is initial in the category of term/formula pairs. -/
theorem twoSorts_haveInitial [HasInitial D] : HasInitial (D × D) := by
  let z : IsInitial ((⊥_ D, ⊥_ D) : D × D) := IsInitial.ofUniqueHom
    (fun X ↦ CategoryTheory.Prod.mkHom (initial.to X.1) (initial.to X.2))
    (fun _ f ↦ CategoryTheory.Prod.hom_ext (initialIsInitial.hom_ext f.1 _)
      (initialIsInitial.hom_ext f.2 _))
  exact z.hasInitial

private theorem fst_preserves [HasColimitsOfShape ℕ D] :
    PreservesColimitsOfShape ℕ (CategoryTheory.Prod.fst D D) where
  preservesColimit {K} := preservesColimit_of_preserves_colimit_cocone
    (productColimitCocone K).isColimit (colimit.isColimit _)

private theorem snd_preserves [HasColimitsOfShape ℕ D] :
    PreservesColimitsOfShape ℕ (CategoryTheory.Prod.snd D D) where
  preservesColimit {K} := preservesColimit_of_preserves_colimit_cocone
    (productColimitCocone K).isColimit (colimit.isColimit _)

/-- Applying two colimit-preserving functors to the two sorts preserves their joint
sequential colimits. This applies in particular to pulling back a pair of parameter objects. -/
theorem prod_preservesSequential [HasColimitsOfShape ℕ C] (F G : C ⥤ D)
    [PreservesColimitsOfShape ℕ F] [PreservesColimitsOfShape ℕ G] :
    PreservesColimitsOfShape ℕ (F.prod G) := by
  let := fst_preserves (D := C)
  let := snd_preserves (D := C)
  exact ⟨fun {_} ↦ ⟨fun {_} hc ↦ ⟨componentIsColimit _
    (isColimitOfPreserves (CategoryTheory.Prod.fst C C ⋙ F) hc)
    (isColimitOfPreserves (CategoryTheory.Prod.snd C C ⋙ G) hc)⟩⟩⟩

section Syntax

variable [HasFiniteProducts D] [HasFiniteCoproducts D]
variable [PreservesColimitsOfShape ℕ (lim (J := Discrete WalkingPair) (C := D))]

/-- Every two-sorted polynomial of the syntax construction preserves sequential colimits. -/
theorem polynomial_preservesSequential [HasColimitsOfShape ℕ D] (p : SyntaxPolynomial D) :
    PreservesColimitsOfShape ℕ p.eval := by
  induction p with
  | term => exact fst_preserves
  | formula => exact snd_preserves
  | coefficient X => exact SequentialSliceColimits.constantPreservesSequential D X
  | unit => exact SequentialSliceColimits.constantPreservesSequential D (⊤_ D)
  | product p q hp hq => exact product_preserves p.eval q.eval
  | sum p q hp hq => exact sum_preserves p.eval q.eval

/-- Both sorts of the syntax endofunctor preserve sequential colimits jointly. -/
theorem joint_preservesSequential [HasColimitsOfShape ℕ D] (p q : SyntaxPolynomial D) :
    PreservesColimitsOfShape ℕ (SyntaxPolynomial.jointFunctor p q) := by
  let := polynomial_preservesSequential p
  let := polynomial_preservesSequential q
  exact ⟨fun {_} ↦ ⟨fun {_} hc ↦ ⟨componentIsColimit _
    (isColimitOfPreserves p.eval hc) (isColimitOfPreserves q.eval hc)⟩⟩⟩

/-- The actual list endofunctor `X ↦ 1 + V × X` preserves sequential colimits. -/
theorem list_preservesSequential (V : D) : PreservesColimitsOfShape ℕ (listFunctor V) := by
  let := SequentialSliceColimits.constantPreservesSequential (B := D) D (⊤_ D)
  let := SequentialSliceColimits.constantPreservesSequential (B := D) D V
  let := product_preserves ((Functor.const D).obj V) (𝟭 D)
  exact sum_preserves ((Functor.const D).obj (⊤_ D))
    (pairDiagram ((Functor.const D).obj V) (𝟭 D) ⋙ lim)

end Syntax

section Rules

variable [Regular D]

/-- The power functor uses the inference presentation's conventions for zero and one. -/
def finitePowerFunctor (n : ℕ) : D ⥤ D where
  obj X := finitePower X n
  map f := finitePowerMap f n
  map_id X := finitePowerMap_id X n
  map_comp f g := finitePowerMap_comp f g n

/-- Finite powers preserve sequential colimits when binary products commute with them. -/
theorem finitePower_preservesSequential
    [PreservesColimitsOfShape ℕ (lim (J := Discrete WalkingPair) (C := D))] (n : ℕ) :
    PreservesColimitsOfShape ℕ (finitePowerFunctor (D := D) n) := by
  induction n with
  | zero => exact SequentialSliceColimits.constantPreservesSequential D (⊤_ D)
  | succ n ih =>
    cases n with
    | zero => exact inferInstanceAs (PreservesColimitsOfShape ℕ (𝟭 D))
    | succ n => exact product_preserves (finitePowerFunctor (n + 1)) (𝟭 D)

variable {F : D} {N : ℕ} (R : RulePresentation F N)

/-- At arity zero the slice object is the constant rule coefficient with its own conclusion map. -/
def nullaryRuleIso (Q : Over F) : Over.mk (R.ruleConclusion Q 0) ≅ Over.mk (R.conclusion 0) :=
  Over.isoMk
    { hom := pullback.fst _ _
      inv := R.nullaryRule Q
      hom_inv_id := by
        apply pullback.hom_ext
        · simp [RulePresentation.nullaryRule]
        · exact terminalIsTerminal.hom_ext _ _
      inv_hom_id := R.nullaryRule_fst Q }
    rfl

private def incidenceDiagram (i : Fin (N + 1)) : Over F ⥤ WalkingCospan ⥤ D where
  obj Q := cospan (R.premises i) (finitePowerMap Q.hom i.val)
  map {Q Q'} f := cospanHomMk (𝟙 _) (𝟙 _) (finitePowerMap f.left i.val)
    (by simp) (by simp [← finitePowerMap_comp])
  map_id Q := by ext j; rcases j with _ | (_ | _) <;> simp
  map_comp f g := by ext j; rcases j with _ | (_ | _) <;> simp [finitePowerMap_comp]

/-- The underlying arity-`i` component is `Rᵢ ×_{Fⁱ} Qⁱ`. -/
def ruleSummand (i : Fin (N + 1)) : Over F ⥤ D where
  obj Q := R.ruleObject Q i
  map f := R.ruleMap f i
  map_id Q := R.ruleMap_id Q i
  map_comp f g := R.ruleMap_comp f g i

private def incidenceLimitIso (i : Fin (N + 1)) :
    incidenceDiagram R i ⋙ lim ≅ ruleSummand R i :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {Q Q'} f ↦ by
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    apply pullback.hom_ext
    · change limMap ((incidenceDiagram R i).map f) ≫ limit.π _ WalkingCospan.left = _
      rw [limMap_π]
      simp [incidenceDiagram, ruleSummand]
    · change limMap ((incidenceDiagram R i).map f) ≫ limit.π _ WalkingCospan.right = _
      rw [limMap_π]
      simp [incidenceDiagram, ruleSummand])

variable [PreservesColimitsOfShape ℕ (lim (J := Discrete WalkingPair) (C := D))]
variable [PreservesColimitsOfShape ℕ (lim (J := WalkingCospan) (C := D))]

/-- Pullback along the premise map preserves the sequential colimit of proof tuples. -/
theorem ruleSummand_preservesSequential (i : Fin (N + 1)) :
    PreservesColimitsOfShape ℕ (ruleSummand R i) := by
  let : PreservesColimitsOfShape ℕ (incidenceDiagram R i) := by
    apply preservesColimitsOfShape_of_evaluation
    rintro (_ | _ | _)
    · exact SequentialSliceColimits.constantPreservesSequential D (finitePower F i.val)
    · exact SequentialSliceColimits.constantPreservesSequential D (R.instances i)
    · let := finitePower_preservesSequential (D := D) i.val
      exact inferInstanceAs (PreservesColimitsOfShape ℕ (Over.forget F ⋙ finitePowerFunctor i.val))
  exact preservesColimitsOfShape_of_natIso (incidenceLimitIso R i)

private def summandDiagram : Over F ⥤ Discrete (Fin (N + 1)) ⥤ D where
  obj Q := Discrete.functor (R.ruleObject Q)
  map f := Discrete.natTrans (fun j ↦ R.ruleMap f j.as)
  map_id Q := by ext j; exact R.ruleMap_id Q j.as
  map_comp f g := by ext j; exact R.ruleMap_comp f g j.as

/-- Sequential colimits of the actual inference endofunctor are computed on the underlying
objects. Its structure morphism sends each rule instance to its declared conclusion. -/
theorem inference_preservesSequential [HasFiniteCoproducts D] :
    PreservesColimitsOfShape ℕ R.inference := by
  let : PreservesColimitsOfShape ℕ (summandDiagram R) := by
    apply preservesColimitsOfShape_of_evaluation
    exact fun j ↦ ruleSummand_preservesSequential R j.as
  let : PreservesColimitsOfShape ℕ (R.inference ⋙ Over.forget F) :=
    inferInstanceAs (PreservesColimitsOfShape ℕ (summandDiagram R ⋙ colim))
  exact preservesColimitsOfShape_of_reflects_of_preserves R.inference (Over.forget F)

end Rules

section InitialAlgebras

variable [HasColimitsOfShape ℕ D] [HasFiniteCoproducts D]
variable [PreservesFiniteLimits (colim : (ℕ ⥤ D) ⥤ D)]

/-- An initial algebra for lists with the given coefficient. -/
def listInitial [HasFiniteLimits D] (V : D) :
    Σ A : Endofunctor.Algebra (listFunctor V), IsInitial A := by
  let := SequentialSliceColimits.limPreservesSequential D (Discrete WalkingPair)
  let := list_preservesSequential V
  exact SequentialInitialAlgebra.initialAlgebra (listFunctor V)

/-- An initial algebra for any pair of finite term and formula constructor polynomials. -/
def syntaxInitial [HasFiniteLimits D] (p q : SyntaxPolynomial D) :
    Σ A : Endofunctor.Algebra (SyntaxPolynomial.jointFunctor p q), IsInitial A := by
  let := SequentialSliceColimits.limPreservesSequential D (Discrete WalkingPair)
  let := joint_preservesSequential p q
  let := twoSorts_haveInitial (D := D)
  let := twoSorts_haveSequential (D := D)
  exact SequentialInitialAlgebra.initialAlgebra (SyntaxPolynomial.jointFunctor p q)

/-- An initial algebra of derivations with the given arities, premises and conclusions. -/
def inferenceInitial [Regular D] {F : D} {N : ℕ} (R : RulePresentation F N) :
    Σ A : Endofunctor.Algebra R.inference, IsInitial A := by
  let := SequentialSliceColimits.limPreservesSequential D (Discrete WalkingPair)
  let := SequentialSliceColimits.limPreservesSequential D WalkingCospan
  let := inference_preservesSequential R
  exact SequentialInitialAlgebra.initialAlgebra R.inference

attribute [local instance] SequentialSliceColimits.sliceHasFiniteLimits RegularSlices.regular

/-- The alphabet may vary over the starting parameter object `P`. -/
def listInitialInSlice [HasFiniteLimits D] (P : D) (V : Over P) :
    Σ A : Endofunctor.Algebra (listFunctor V), IsInitial A := by
  let := SequentialSliceColimits.sliceColimPreservesFiniteLimits D P
  exact listInitial V

/-- The syntax coefficients may be arbitrary objects over the starting parameter. -/
def syntaxInitialInSlice [HasFiniteLimits D] (P : D) (p q : SyntaxPolynomial (Over P)) :
    Σ A : Endofunctor.Algebra (SyntaxPolynomial.jointFunctor p q), IsInitial A := by
  let := SequentialSliceColimits.sliceColimPreservesFiniteLimits D P
  exact syntaxInitial p q

/-- All premise and conclusion maps may vary over `P`. The algebra is in the slice of
`Over P` over its given formula object. -/
def inferenceInitialInSlice [Regular D] (P : D) {F : Over P} {N : ℕ}
    (R : RulePresentation F N) : Σ A : Endofunctor.Algebra R.inference, IsInitial A := by
  let := SequentialSliceColimits.sliceColimPreservesFiniteLimits D P
  exact inferenceInitial R

end InitialAlgebras

end CategoricalEssentialIncompleteness.V46.SequentialSyntaxRules
