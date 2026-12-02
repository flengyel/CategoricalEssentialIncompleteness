module

public import CategoricalEssentialIncompleteness.V46SyntaxConstructorImageComparison

/-! # The joint syntax structure on the coproduct of its two sort fibers -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v v' u u'
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
variable {C : Type u} [Category.{v} C] [Regular C] [FinitaryExtensive C]

def assembly (Q : Over (sorts C)) : (sortPair Q).1 ⨿ (sortPair Q).2 ≅ Q.left := SumFibers.coverIso Q.hom

@[reassoc] theorem assembly_left (Q : Over (sorts C)) : coprod.inl ≫ (assembly Q).hom = fiberInclusion Q .term :=
  coprod.inl_desc _ _
@[reassoc] theorem assembly_right (Q : Over (sorts C)) : coprod.inr ≫ (assembly Q).hom = fiberInclusion Q .formula :=
  coprod.inr_desc _ _

theorem assembly_natural {Q S : Over (sorts C)} (k : Q ⟶ S) :
    coprod.map (fiberMap k .term) (fiberMap k .formula) ≫ (assembly S).hom = (assembly Q).hom ≫ k.left := by
  apply coprod.hom_ext
  · rw [coprod.inl_map_assoc, assembly_left, fiberMap_inclusion, assembly_left_assoc]
  · rw [coprod.inr_map_assoc, assembly_right, fiberMap_inclusion, assembly_right_assoc]

variable (V : C) (σ π : ℕ → C) (d : ℕ)
local notation "R" => rules V σ π d

theorem assembledPolynomialIso (Q : Over (sorts C)) :
    coprod.map ((polynomialIso V σ π d).hom.app Q).1 ((polynomialIso V σ π d).hom.app Q).2 =
      (assembly ((R).inference.obj Q)).hom ≫ (combinedIso V σ π Q d).hom := by
  apply coprod.hom_ext
  · rw [coprod.inl_map, assembly_left_assoc]
    change (fiberMap (overIso V σ π Q d).hom .term ≫ (splitGlue (syntaxPair V σ π (sortPair Q) d)).hom.1) ≫ coprod.inl = _
    exact (Category.assoc _ _ _).trans ((congrArg (fiberMap (overIso V σ π Q d).hom .term ≫ ·)
      (splitGlue_inl (syntaxPair V σ π (sortPair Q) d))).trans (fiberMap_inclusion (overIso V σ π Q d).hom .term))
  · rw [coprod.inr_map, assembly_right_assoc]
    change (fiberMap (overIso V σ π Q d).hom .formula ≫ (splitGlue (syntaxPair V σ π (sortPair Q) d)).hom.2) ≫ coprod.inr = _
    exact (Category.assoc _ _ _).trans ((congrArg (fiberMap (overIso V σ π Q d).hom .formula ≫ ·)
      (splitGlue_inr (syntaxPair V σ π (sortPair Q) d))).trans (fiberMap_inclusion (overIso V σ π Q d).hom .formula))

abbrev syntaxOfRules (A : Endofunctor.Algebra (R).inference) :=
  AlgebraTransport.mappedAlgebra categoryEquivalence (polynomialIso V σ π d) A

@[reassoc] theorem assembledStructure (A : Endofunctor.Algebra (R).inference) :
    (combinedIso V σ π A.a d).hom ≫ coprod.map (syntaxOfRules V σ π d A).str.1 (syntaxOfRules V σ π d A).str.2 ≫ (assembly A.a).hom =
      A.str.left := by
  let α := polynomialIso V σ π d
  let B := syntaxOfRules V σ π d A
  have he : α.hom.app A.a ≫ B.str = categoryEquivalence.functor.map A.str := by
    change α.hom.app A.a ≫ α.inv.app A.a ≫ _ = _
    rw [Iso.hom_inv_id_app_assoc]
  have h₁ : (α.hom.app A.a).1 ≫ B.str.1 = fiberMap A.str .term := congrArg Prod.fst he
  have h₂ : (α.hom.app A.a).2 ≫ B.str.2 = fiberMap A.str .formula := congrArg Prod.snd he
  apply (cancel_epi (assembly ((R).inference.obj A.a)).hom).mp
  rw [← Category.assoc, ← assembledPolynomialIso, coprod.map_map_assoc, h₁, h₂, assembly_natural]

variable {D : Type u'} [Category.{v'} D] [Regular D] [FinitaryExtensive D]
variable (K : C ⥤ D) [PreservesFiniteLimits K] [PreservesFiniteCoproducts K]

theorem assembly_image (Q : Over (sorts C)) :
    K.map (assembly Q).hom = (sumImageIso K (mappedFiberIso K Q .term) (mappedFiberIso K Q .formula)).hom ≫ (assembly (mappedFamily K Q)).hom := by
  apply (cancel_epi (coprodComparison K _ _)).mp
  apply coprod.hom_ext
  · rw [coprodComparison_inl_assoc, ← K.map_comp, assembly_left, coprodComparison_inl_assoc, sumImage_left_assoc,
      assembly_left, mappedFiber_inclusion]
  · rw [coprodComparison_inr_assoc, ← K.map_comp, assembly_right, coprodComparison_inr_assoc, sumImage_right_assoc,
      assembly_right, mappedFiber_inclusion]

end CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
