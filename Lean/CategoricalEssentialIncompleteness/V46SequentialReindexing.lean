module

public import CategoricalEssentialIncompleteness.V46FiniteSortPolynomials
public import CategoricalEssentialIncompleteness.V46SyntacticSyntaxTerminal
public import CategoricalEssentialIncompleteness.V46LaxPolynomialCoherence
public import CategoricalEssentialIncompleteness.V46DiagramPolynomialComparison
public import CategoricalEssentialIncompleteness.V46SequentialSyntaxRules
public import CategoricalEssentialIncompleteness.V46SequentialInitialAlgebra
public import CategoricalEssentialIncompleteness.V46SequentialSliceColimits
public import CategoricalEssentialIncompleteness.V46FiniteInferenceEvaluation
public import CategoricalEssentialIncompleteness.V46RegularSlices

/-! # Reindexing the initial algebras of the finite constructors -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.SequentialReindexing

universe v w u t j
variable {C : Type u} [Category.{v} C] {D : Type t} [Category.{w} D]

/-- The same initial-chain algebra in the source works for every comparison functor. -/
def mappedInitial (H : C ⥤ C) (K : D ⥤ D) (U : C ⥤ D) (e : U ⋙ K ≅ H ⋙ U)
    [HasInitial C] [HasColimitsOfShape ℕ C] [PreservesColimitsOfShape ℕ H]
    [PreservesColimitsOfShape ℕ K] [PreservesColimitsOfShape ℕ U]
    (h : IsInitial (U.obj (⊥_ C))) :
    IsInitial (SequentialInitialAlgebra.mapAlgebra H K U e
      (SequentialInitialAlgebra.initialAlgebra H).1) :=
  SequentialInitialAlgebra.reindexedIsInitial H initialIsInitial
    (colimit.cocone _) (colimit.isColimit _) K U e h

section PolynomialComparison
universe v₁ v₂ u₁ u₂
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasFiniteProducts C] [HasFiniteCoproducts C]
  [HasFiniteProducts D] [HasFiniteCoproducts D]
  (G : C ⥤ D) [PreservesFiniteProducts G] [PreservesFiniteCoproducts G]

/-- The polynomial comparison applies the functor to each coefficient, including in both sorts. -/
def syntaxComparison (p q : SyntaxPolynomial C) :
    SyntaxPolynomial.jointFunctor p q ⋙ G.prod G ≅ G.prod G ⋙
      SyntaxPolynomial.jointFunctor (p.mapCoefficients G.obj) (q.mapCoefficients G.obj) := by
  let χ : ∀ X : C, G.obj (id X) ⟶ G.obj X := fun _ => 𝟙 _
  letI : ∀ X, IsIso (χ X) := fun _ => inferInstanceAs (IsIso (𝟙 _))
  let η := LaxPolynomialComparison.joint G χ p q
  letI : ∀ X, IsIso (η.app X) := fun X => by
    change IsIso (CategoryTheory.Prod.mkHom
      (LaxPolynomialComparison.component G χ p X) (LaxPolynomialComparison.component G χ q X))
    exact (asIso (LaxPolynomialComparison.component G χ p X)).prod
      (asIso (LaxPolynomialComparison.component G χ q X)) |>.isIso_hom
  letI := NatIso.isIso_of_isIso_app η
  simpa only [SyntaxPolynomial.mapCoefficients_id] using asIso η

/-- Naturality of the list comparison is the naturality of the polynomial
`1 + V × term` at a pair of copies of the list carrier. -/
def listComparison (V : C) :
    listFunctor V ⋙ G ≅ G ⋙ listFunctor (G.obj V) := by
  let p : SyntaxPolynomial C := .sum .unit (.product (.coefficient V) .term)
  let χ : ∀ X : C, G.obj (id X) ⟶ G.obj X := fun _ => 𝟙 _
  letI : ∀ X, IsIso (χ X) := fun _ => inferInstanceAs (IsIso (𝟙 _))
  exact NatIso.ofComponents
    (fun X => asIso (LaxPolynomialComparison.component G χ p (X, X)))
    (fun {_ _} f => LaxPolynomialComparison.naturality G χ p (CategoryTheory.Prod.mkHom f f))
end PolynomialComparison


/-- The domain comparison for reindexing any morphism of families is cartesian. -/
theorem pullbackMapSquare [HasPullbacks C] {P Q : C} (u : Q ⟶ P)
    {X Y : Over P} (f : X ⟶ Y) :
    IsPullback ((Over.pullback u).map f).left (pullback.fst X.hom u)
      (pullback.fst Y.hom u) f.left := by
  apply IsPullback.of_right _ (by simp) (IsPullback.of_hasPullback Y.hom u).flip
  simpa using (IsPullback.of_hasPullback X.hom u).flip

/-- Universality of finite sums makes reindexing preserve them, including the empty sum. -/
theorem pullbackPreservesFiniteCoproducts [HasPullbacks C] [FinitaryExtensive C]
    {P Q : C} (u : Q ⟶ P) : PreservesFiniteCoproducts (Over.pullback u) where
  preserves J := by
    constructor
    intro K
    constructor
    intro c hc
    let B := Over.pullback u ⋙ Over.forget Q
    let π : K ⋙ B ⟶ K ⋙ Over.forget P := {
      app j := pullback.fst (K.obj j).hom u
      naturality _ _ f := by simp [B] }
    apply Nonempty.intro
    apply isColimitOfReflects (Over.forget Q)
    let hd := isColimitOfPreserves (Over.forget P) hc
    exact (FinitaryPreExtensive.isUniversal_finiteCoproducts hd (B.mapCocone c) π
      (pullback.fst c.pt.hom u) (by ext j; simp [B, π])
      (fun {_ _} f => pullbackMapSquare u (K.map f))
      (fun j => pullbackMapSquare u (c.ι.app j))).some

/-- Postcomposition on a slice inherits preservation of a colimit shape from its functor. -/
theorem overPost_preservesColimitsOfShape (J : Type j) [SmallCategory J] (G : C ⥤ D)
    [HasColimitsOfShape J C] [PreservesColimitsOfShape J G] (F : C) :
    PreservesColimitsOfShape J (Over.post (X := F) G) := by
  let : PreservesColimitsOfShape J ((Over.post (X := F) G) ⋙ Over.forget (G.obj F)) :=
    inferInstanceAs (PreservesColimitsOfShape J (Over.forget F ⋙ G))
  exact preservesColimitsOfShape_of_reflects_of_preserves (Over.post G) (Over.forget _)

section Map
variable [HasColimitsOfShape ℕ C] [HasColimitsOfShape ℕ D]
  [HasFiniteCoproducts C] [HasFiniteCoproducts D]
  [PreservesFiniteLimits (colim : (ℕ ⥤ C) ⥤ C)]
  [PreservesFiniteLimits (colim : (ℕ ⥤ D) ⥤ D)]
variable (G : C ⥤ D) [PreservesColimitsOfShape ℕ G] [PreservesFiniteCoproducts G]

/-- The transported list algebra is initial for lists on the transported alphabet. -/
def mappedListInitial [HasFiniteLimits C] [HasFiniteLimits D] [PreservesFiniteLimits G]
    (V : C) : IsInitial (SequentialInitialAlgebra.mapAlgebra _ _ G (listComparison G V).symm
      (SequentialSyntaxRules.listInitial V).1) := by
  let := SequentialSliceColimits.limPreservesSequential C (Discrete WalkingPair)
  let := SequentialSliceColimits.limPreservesSequential D (Discrete WalkingPair)
  let := SequentialSyntaxRules.list_preservesSequential V
  let := SequentialSyntaxRules.list_preservesSequential (G.obj V)
  exact mappedInitial _ _ G _ (initialIsInitial.isInitialObj G _)

/-- Reindex the complete rule family, carrying each incidence pullback and its
conclusion map along the given functor. -/
def mappedInferenceInitial [Regular C] [Regular D] [PreservesFiniteLimits G]
    {F : C} {N : ℕ} (R : RulePresentation F N) :
    IsInitial (SequentialInitialAlgebra.mapAlgebra _ _ (Over.post G)
      (FiniteInferenceEvaluation.comparison G R).symm (SequentialSyntaxRules.inferenceInitial R).1) := by
  let := SequentialSliceColimits.limPreservesSequential C (Discrete WalkingPair)
  let := SequentialSliceColimits.limPreservesSequential D (Discrete WalkingPair)
  let := SequentialSliceColimits.limPreservesSequential C WalkingCospan
  let := SequentialSliceColimits.limPreservesSequential D WalkingCospan
  let := SequentialSyntaxRules.inference_preservesSequential R
  let := SequentialSyntaxRules.inference_preservesSequential (FiniteRuleTransport.mappedRules G R)
  let := overPost_preservesColimitsOfShape ℕ G F
  let := overPost_preservesColimitsOfShape (Discrete PEmpty.{1}) G F
  exact mappedInitial _ _ _ _ (initialIsInitial.isInitialObj (Over.post G) _)

end Map

section Pullback
attribute [local instance] SequentialSliceColimits.sliceHasFiniteLimits RegularSlices.regular
attribute [local instance] pullbackPreservesFiniteCoproducts
variable [HasColimitsOfShape ℕ C] [FinitaryExtensive C] {P Q : C}

section Lists
variable [HasFiniteLimits C] [PreservesFiniteLimits (colim : (ℕ ⥤ C) ⥤ C)]

/-- Pullback of the constructed list algebra is initial for the pulled-back alphabet. -/
def reindexedListInitial (u : Q ⟶ P) (V : Over P) :
    IsInitial (SequentialInitialAlgebra.mapAlgebra _ _ (Over.pullback u)
      (listComparison (Over.pullback u) V).symm (SequentialSyntaxRules.listInitialInSlice P V).1) := by
  let := SequentialSliceColimits.sliceColimPreservesFiniteLimits C P
  let := SequentialSliceColimits.sliceColimPreservesFiniteLimits C Q
  let := SequentialSliceColimits.pullbackPreservesSequential C u
  exact mappedListInitial (Over.pullback u) V

end Lists

/-- A family of axioms and rule instances over any parameter object remains initial
after pullback: both the incidence pullbacks and the conclusion maps are reindexed. -/
def reindexedInferenceInitial [Regular C] [PreservesFiniteLimits (colim : (ℕ ⥤ C) ⥤ C)]
    (u : Q ⟶ P) {F : Over P} {N : ℕ} (R : RulePresentation F N) :
    IsInitial (SequentialInitialAlgebra.mapAlgebra _ _ (Over.post (Over.pullback u))
      (FiniteInferenceEvaluation.comparison (Over.pullback u) R).symm
      (SequentialSyntaxRules.inferenceInitialInSlice P R).1) := by
  let := SequentialSliceColimits.sliceColimPreservesFiniteLimits C P
  let := SequentialSliceColimits.sliceColimPreservesFiniteLimits C Q
  let := SequentialSliceColimits.pullbackPreservesSequential C u
  exact mappedInferenceInitial (Over.pullback u) R

end Pullback

section SyntaxStability
universe v₃ v₄ u₃ u₄
variable {C : Type u₃} {D : Type u₄} [Category.{v₃} C] [Category.{v₄} D]
def initialPair {D : Type*} [Category* D] {X Y : D} (h : IsInitial X) (k : IsInitial Y) :
    IsInitial ((X,Y) : D × D) :=
  IsInitial.ofUniqueHom (fun Z => CategoryTheory.Prod.mkHom (h.to Z.1) (k.to Z.2))
    (fun _ f => CategoryTheory.Prod.hom_ext (h.hom_ext f.1 _) (k.hom_ext f.2 _))

variable [HasColimitsOfShape ℕ C] [HasColimitsOfShape ℕ D]
  [HasFiniteCoproducts C] [HasFiniteCoproducts D] [HasFiniteLimits C] [HasFiniteLimits D]
  [PreservesFiniteLimits (colim : (ℕ ⥤ C) ⥤ C)]
  [PreservesFiniteLimits (colim : (ℕ ⥤ D) ⥤ D)]

/-- Transporting the initial pair of syntax algebras preserves its initiality. -/
def mappedSyntaxInitialWith (G : C ⥤ D) [PreservesFiniteLimits G] [PreservesFiniteCoproducts G]
    [PreservesColimitsOfShape ℕ G] (p q : SyntaxPolynomial C) (p' q' : SyntaxPolynomial D)
    (e : SyntaxPolynomial.jointFunctor p q ⋙ G.prod G ≅ G.prod G ⋙ SyntaxPolynomial.jointFunctor p' q') :
    IsInitial (SequentialInitialAlgebra.mapAlgebra _ _ (G.prod G) e.symm
      (SequentialSyntaxRules.syntaxInitial p q).1) := by
  let := SequentialSliceColimits.limPreservesSequential C (Discrete WalkingPair)
  let := SequentialSliceColimits.limPreservesSequential D (Discrete WalkingPair)
  let := SequentialSyntaxRules.joint_preservesSequential p q
  let := SequentialSyntaxRules.joint_preservesSequential p' q'
  let := SequentialSyntaxRules.twoSorts_haveInitial (D := C)
  let := SequentialSyntaxRules.twoSorts_haveSequential (D := C)
  let := SequentialSyntaxRules.prod_preservesSequential G G
  apply mappedInitial
  let z := initialIsInitial (C := C)
  let e := (initialPair z z).uniqueUpToIso (initialIsInitial (C := C × C))
  exact (initialPair (z.isInitialObj G _) (z.isInitialObj G _)).ofIso ((G.prod G).mapIso e)

/-- Transporting the initial pair of syntax algebras preserves its initiality. -/
def mappedSyntaxInitial (G : C ⥤ D) [PreservesFiniteLimits G] [PreservesFiniteCoproducts G]
    [PreservesColimitsOfShape ℕ G] (p q : SyntaxPolynomial C) :
    IsInitial (SequentialInitialAlgebra.mapAlgebra _ _ (G.prod G) (syntaxComparison G p q).symm
      (SequentialSyntaxRules.syntaxInitial p q).1) :=
  mappedSyntaxInitialWith G p q _ _ (syntaxComparison G p q)

end SyntaxStability

section SyntaxPullback
attribute [local instance] SequentialSliceColimits.sliceHasFiniteLimits pullbackPreservesFiniteCoproducts
universe v₃ u₃
variable {C : Type u₃} [Category.{v₃} C] [HasColimitsOfShape ℕ C] [FinitaryExtensive C]
  [HasFiniteLimits C] [PreservesFiniteLimits (colim : (ℕ ⥤ C) ⥤ C)] {P Q : C}

/-- Reindexing both syntax sorts along any parameter morphism gives the initial algebra
for the term and formula constructors with pulled-back coefficients. -/
def reindexedSyntaxInitial (u : Q ⟶ P) (p q : SyntaxPolynomial (Over P)) :
    IsInitial (SequentialInitialAlgebra.mapAlgebra _ _ ((Over.pullback u).prod (Over.pullback u))
      (syntaxComparison (Over.pullback u) p q).symm
      (SequentialSyntaxRules.syntaxInitialInSlice P p q).1) := by
  let := SequentialSliceColimits.sliceColimPreservesFiniteLimits C P
  let := SequentialSliceColimits.sliceColimPreservesFiniteLimits C Q
  let := SequentialSliceColimits.pullbackPreservesSequential C u
  exact mappedSyntaxInitial (Over.pullback u) p q

end SyntaxPullback


private def fixedProductDiagram (P : C) : C ⥤ Discrete WalkingPair ⥤ C where
  obj X := pair P X
  map f := mapPair (𝟙 _) f
  map_id X := by ext ⟨j⟩; cases j <;> simp
  map_comp f g := by ext ⟨j⟩; cases j <;> simp

/-- The constant family of a sequential colimit is the colimit of the constant families. -/
theorem constantPreservesSequential [HasFiniteLimits C] [HasColimitsOfShape ℕ C]
    [PreservesFiniteLimits (colim : (ℕ ⥤ C) ⥤ C)] (P : C) :
    PreservesColimitsOfShape ℕ (constantFamilyFunctor P) := by
  let : PreservesColimitsOfShape ℕ (fixedProductDiagram P) := by
    apply preservesColimitsOfShape_of_evaluation
    rintro ⟨_ | _⟩
    · exact SequentialSliceColimits.constantPreservesSequential C P
    · exact inferInstanceAs (PreservesColimitsOfShape ℕ (𝟭 C))
  let := SequentialSliceColimits.limPreservesSequential C (Discrete WalkingPair)
  let : PreservesColimitsOfShape ℕ (constantFamilyFunctor P ⋙ Over.forget P) :=
    inferInstanceAs (PreservesColimitsOfShape ℕ (fixedProductDiagram P ⋙ lim))
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (Over.forget P)

section ConstantSyntax
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
theorem constantParameterComparison_isIso (P : D) (X : D × D) (p : SyntaxPolynomial D) :
    IsIso (SyntaxPolynomial.parameterComparison P X p) := by
  let F := constantFamilyFunctor P
  let : PreservesFiniteLimits F := SliceBaseChangeGeometry.constant_preservesFiniteLimits P
  let : PreservesFiniteCoproducts F := FiniteSorts.constant_preservesFiniteCoproducts P
  induction p with
  | term => change IsIso (𝟙 _); infer_instance
  | formula => change IsIso (𝟙 _); infer_instance
  | coefficient C => change IsIso (𝟙 _); infer_instance
  | unit =>
      have hF : IsTerminal (F.obj (⊤_ D)) :=
        terminalIsTerminal.ofIso (asIso (terminalComparison F)).symm
      exact isIso_of_isTerminal terminalIsTerminal hF (constantUnitComparison P)
  | product p q hp hq =>
      let := hp
      let := hq
      let : IsIso (constantProductComparison P (p.eval.obj X) (q.eval.obj X)) :=
        (parameterStepIso P (p.eval.obj X) (q.eval.obj X)).isIso_inv
      change IsIso (prod.map (SyntaxPolynomial.parameterComparison P X p)
        (SyntaxPolynomial.parameterComparison P X q) ≫
          constantProductComparison P (p.eval.obj X) (q.eval.obj X))
      infer_instance
  | sum p q hp hq =>
      let := hp
      let := hq
      change IsIso (coprod.map (SyntaxPolynomial.parameterComparison P X p)
        (SyntaxPolynomial.parameterComparison P X q) ≫
          coprodComparison F (p.eval.obj X) (q.eval.obj X))
      infer_instance

/-- The inverse components are the original parameter-comparison morphisms. -/
def constantPolynomialIso (P : D) (p : SyntaxPolynomial D) :
    p.eval ⋙ constantFamilyFunctor P ≅
      (constantFamilyFunctor P).prod (constantFamilyFunctor P) ⋙
        (p.withParameters P).eval := by
  let F := constantFamilyFunctor P
  let β : F.prod F ⋙ (p.withParameters P).eval ≅ p.eval ⋙ F :=
    NatIso.ofComponents (fun X => by
      letI := constantParameterComparison_isIso P X p
      exact asIso (SyntaxPolynomial.parameterComparison P X p)) (by
        intro X Y f
        change (p.withParameters P).eval.map (F.map f.1, F.map f.2) ≫
          SyntaxPolynomial.parameterComparison P Y p =
            SyntaxPolynomial.parameterComparison P X p ≫ F.map (p.eval.map f)
        exact SyntaxPolynomial.parameterComparison_natural P f p)
  exact β.symm

theorem constantPolynomialIso_inv_app (P : D) (p : SyntaxPolynomial D) (X : D × D) :
    (constantPolynomialIso P p).inv.app X =
      SyntaxPolynomial.parameterComparison P X p := rfl

/-- The two sort comparisons give the change of parameter for the joint syntax functor. -/
def constantJointIso (P : D) (p q : SyntaxPolynomial D) :
    SyntaxPolynomial.jointFunctor p q ⋙
      (constantFamilyFunctor P).prod (constantFamilyFunctor P) ≅
        (constantFamilyFunctor P).prod (constantFamilyFunctor P) ⋙
          SyntaxPolynomial.jointFunctor (p.withParameters P)
            (q.withParameters P) := by
  refine NatIso.ofComponents (fun X => ?_) ?_
  · exact
      { hom := ((constantPolynomialIso P p).hom.app X, (constantPolynomialIso P q).hom.app X)
        inv := ((constantPolynomialIso P p).inv.app X, (constantPolynomialIso P q).inv.app X)
        hom_inv_id := by
          apply Prod.ext
          · exact Iso.hom_inv_id_app (constantPolynomialIso P p) X
          · exact Iso.hom_inv_id_app (constantPolynomialIso P q) X
        inv_hom_id := by
          apply Prod.ext
          · exact Iso.inv_hom_id_app (constantPolynomialIso P p) X
          · exact Iso.inv_hom_id_app (constantPolynomialIso P q) X }
  · intro X Y f
    exact Prod.ext ((constantPolynomialIso P p).hom.naturality f)
      ((constantPolynomialIso P q).hom.naturality f)


/-- Transport along the comparison gives exactly the specified constant-family algebra. -/
theorem constantMappedAlgebra_eq (P : D) (p q : SyntaxPolynomial D)
    (A : Endofunctor.Algebra (SyntaxPolynomial.jointFunctor p q)) :
    SequentialInitialAlgebra.mapAlgebra _ _ _
      (constantJointIso P p q).symm A =
        SyntaxPolynomial.algebraWithParameters p q A P := rfl
/-- The one-sort list polynomial is the term projection of this two-sort expression. -/
abbrev listExpression (V : D) : SyntaxPolynomial D :=
  .sum .unit (.product (.coefficient V) .term)

/-- Change of parameter for the original list endofunctor. -/
def constantListIso (P V : D) :
    constantFamilyFunctor P ⋙ listFunctor (constantFamily P V) ≅
      listFunctor V ⋙ constantFamilyFunctor P :=
  NatIso.ofComponents (fun X => (constantPolynomialIso P (listExpression V)).symm.app (X, X))
    (fun {_ _} f => (constantPolynomialIso P (listExpression V)).inv.naturality
      (CategoryTheory.Prod.mkHom f f))

/-- The transported list algebra is exactly the original nil and cons under parameters. -/
theorem constantMappedListAlgebra_eq (P : D) {V : D} (A : ListAlgebra V) :
    SequentialInitialAlgebra.mapAlgebra _ _ _ (constantListIso P V) A.asAlgebra =
      (A.withParameters P).asAlgebra := by
  dsimp only [SequentialInitialAlgebra.mapAlgebra, ListAlgebra.asAlgebra]
  congr 1
  let F := constantFamilyFunctor P
  change (coprod.map (constantUnitComparison P)
    (prod.map (𝟙 (constantFamily P V)) (𝟙 (constantFamily P A.carrier)) ≫
      constantProductComparison P V A.carrier) ≫
    coprodComparison F _ _) ≫ F.map (coprod.desc A.nil A.cons) =
      coprod.desc (A.withParameters P).nil (A.withParameters P).cons
  rw [Category.assoc]
  apply coprod.hom_ext
  · simp only [coprod.inl_map_assoc, coprodComparison, coprod.inl_desc_assoc,
      ← F.map_comp, coprod.inl_desc]
    apply Over.OverMorphism.ext
    simp [constantUnitComparison, F, ListAlgebra.withParameters, constantFamilyFunctor]
  · simp only [coprod.inr_map_assoc, coprodComparison, coprod.inr_desc_assoc,
      ← F.map_comp, coprod.inr_desc]
    apply Over.OverMorphism.ext
    simp [constantProductComparison, F, ListAlgebra.withParameters, constantFamilyFunctor]

end ConstantSyntax


section Base
attribute [local instance] RegularSlices.regular
variable [Regular C] [FinitaryExtensive C] [HasColimitsOfShape ℕ C]
  [PreservesFiniteLimits (colim : (ℕ ⥤ C) ⥤ C)]

/-- Constant families of the actual constructed syntax algebra carry the specified
constructor structure in the slice and are initial there. -/
def syntaxWithParameters (P : C) (p q : SyntaxPolynomial C) :
    IsInitial (SyntaxPolynomial.algebraWithParameters p q
      (SequentialSyntaxRules.syntaxInitial p q).1 P) := by
  let G := constantFamilyFunctor P
  let : PreservesFiniteLimits G := SliceBaseChangeGeometry.constant_preservesFiniteLimits P
  let : PreservesFiniteCoproducts G := FiniteSorts.constant_preservesFiniteCoproducts P
  let : PreservesColimitsOfShape ℕ G := constantPreservesSequential P
  let := SequentialSliceColimits.sliceColimPreservesFiniteLimits C P
  exact mappedSyntaxInitialWith G p q _ _ (constantJointIso P p q)


def listConstructors {V : C} (A : Endofunctor.Algebra (listFunctor V)) : ListAlgebra V where
  carrier := A.a
  nil := coprod.inl ≫ A.str
  cons := coprod.inr ≫ A.str

omit [HasColimitsOfShape ℕ C] [PreservesFiniteLimits (colim : (ℕ ⥤ C) ⥤ C)] in
theorem listConstructors_as {V : C} (A : Endofunctor.Algebra (listFunctor V)) :
    (listConstructors A).asAlgebra = A := by
  cases A with
  | mk x f =>
    dsimp only [listConstructors, ListAlgebra.asAlgebra]
    congr 1
    apply coprod.hom_ext <;> simp

/-- The initial chain gives the variable-list record of Definition A.1, with its
specified nil and cons preserved for every varying target algebra in each slice. -/
def stableList (V : C) : StableListAlgebra V where
  algebra := listConstructors (SequentialSyntaxRules.listInitial V).1
  initial := by
    rw [listConstructors_as]
    exact (SequentialSyntaxRules.listInitial V).2
  stable P := by
    rw [← constantMappedListAlgebra_eq, listConstructors_as]
    let G := constantFamilyFunctor P
    let : PreservesFiniteLimits G := SliceBaseChangeGeometry.constant_preservesFiniteLimits P
    let : PreservesFiniteCoproducts G := FiniteSorts.constant_preservesFiniteCoproducts P
    let : PreservesColimitsOfShape ℕ G := constantPreservesSequential P
    let := SequentialSliceColimits.sliceColimPreservesFiniteLimits C P
    let := SequentialSliceColimits.limPreservesSequential C (Discrete WalkingPair)
    let := SequentialSliceColimits.limPreservesSequential (Over P) (Discrete WalkingPair)
    let := SequentialSyntaxRules.list_preservesSequential V
    let := SequentialSyntaxRules.list_preservesSequential (constantFamily P V)
    exact mappedInitial _ _ G (constantListIso P V) (initialIsInitial.isInitialObj G _)

/-- Definition A.1 for an arbitrary bounded signature and decidable variable object. -/
def categoricalSyntax (V : C) (σ π : ℕ → C) (d : ℕ) (E : DecidableVariables V) :
    CategoricalSyntax V σ π d where
  decidableVariables := E
  algebra := (SequentialSyntaxRules.syntaxInitial _ _).1
  initial := (SequentialSyntaxRules.syntaxInitial _ _).2
  stable := fun P => syntaxWithParameters P _ _
  lists := stableList V

end Base
end CategoricalEssentialIncompleteness.V46.SequentialReindexing
