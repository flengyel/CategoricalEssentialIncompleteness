module

public import CategoricalEssentialIncompleteness.V46PolynomialImageExpressions

/-! # The structural polynomial comparison for a constant family -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules.ExpressionImage
variable {C : Type u} [Category.{v} C] [Regular C] [FinitaryExtensive C]
variable (P : C)
local notation "K" => constantFamilyFunctor P
local instance : Regular (Over P) := RegularSlices.regular P
local instance : FinitaryExtensive (Over P) := RegularSlices.finitaryExtensive P
local instance : PreservesFiniteLimits (K) := SliceBaseChangeGeometry.constant_preservesFiniteLimits P
local instance : PreservesFiniteCoproducts (K) := FiniteSorts.constant_preservesFiniteCoproducts P

def constant : (p : SyntaxPolynomial C) → ExpressionImage (K) p (p.withParameters P)
  | .term => .term
  | .formula => .formula
  | .unit => .unit
  | .coefficient X => .coefficient X
  | .product p q => .product (constant p) (constant q)
  | .sum p q => .sum (constant p) (constant q)

omit [FinitaryExtensive C] in
theorem constant_unique {p q} (i : ExpressionImage (K) p q) :
    (⟨q, i⟩ : Σ q, ExpressionImage (K) p q) = ⟨p.withParameters P, constant P p⟩ := by
  induction i with
  | term | formula | unit | coefficient => rfl
  | @product p p' q q' i j hi hj =>
    exact congrArg₂ (fun a b => (⟨.product a.1 b.1, .product a.2 b.2⟩ : Σ r, ExpressionImage (K) (.product p q) r)) hi hj
  | @sum p p' q q' i j hi hj =>
    exact congrArg₂ (fun a b => (⟨.sum a.1 b.1, .sum a.2 b.2⟩ : Σ r, ExpressionImage (K) (.sum p q) r)) hi hj

omit [FinitaryExtensive C] in
theorem constant_product_inv (A B : C) : (asIso (prodComparison (K) A B)).inv = constantProductComparison P A B := by
  apply (cancel_epi (prodComparison (K) A B)).mp
  rw [asIso_inv, IsIso.hom_inv_id, SyntaxParameterChange.constant_prodComparison]
  exact (parameterStepIso P A B).hom_inv_id.symm

theorem constant_inv (p : SyntaxPolynomial C) (X : C × C) :
    (evalIso (K) (Iso.refl (((K).prod (K)).obj X)) (constant P p)).inv = SyntaxPolynomial.parameterComparison P X p := by
  induction p with
  | term | formula | coefficient => rfl
  | unit =>
    apply (cancel_mono (terminalComparison (K))).mp
    exact terminalIsTerminal.hom_ext _ _
  | product p q hp hq =>
    change (prod.map _ _ ≫ (asIso (prodComparison (K) _ _)).inv) = prod.map _ _ ≫ constantProductComparison P _ _
    rw [constant_product_inv, hp, hq]
  | sum p q hp hq =>
    change (coprod.map _ _ ≫ coprodComparison (K) _ _) = coprod.map _ _ ≫ constantCoproductComparison P _ _
    rw [hp, hq]
    rfl

def initialWithParameters {p q : SyntaxPolynomial C} {p' q' : SyntaxPolynomial (Over P)}
    (i : ExpressionImage (K) p p') (j : ExpressionImage (K) q q')
    (A : Endofunctor.Algebra (SyntaxPolynomial.jointFunctor p q))
    (h : IsInitial (algebra (K) i j A)) : IsInitial (SyntaxPolynomial.algebraWithParameters p q A P) := by
  let H (a : Σ r, ExpressionImage (K) p r) (b : Σ r, ExpressionImage (K) q r) := IsInitial (algebra (K) a.2 b.2 A)
  have hs := Eq.mp (congrArg₂ H (constant_unique P i) (constant_unique P j)) h
  apply hs.ofIso
  refine Endofunctor.Algebra.isoMk (Iso.refl _) (Prod.ext ?_ ?_)
  · change (SyntaxPolynomial.withParameters P p).eval.map (𝟙 _) ≫ (SyntaxPolynomial.parameterComparison P A.a p ≫ _) =
      ((evalIso (K) _ (constant P p)).inv ≫ _) ≫ 𝟙 _
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    exact congrArg (· ≫ _) (constant_inv P _ A.a).symm
  · change (SyntaxPolynomial.withParameters P q).eval.map (𝟙 _) ≫ (SyntaxPolynomial.parameterComparison P A.a q ≫ _) =
      ((evalIso (K) _ (constant P q)).inv ≫ _) ≫ 𝟙 _
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    exact congrArg (· ≫ _) (constant_inv P _ A.a).symm

end CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules.ExpressionImage
