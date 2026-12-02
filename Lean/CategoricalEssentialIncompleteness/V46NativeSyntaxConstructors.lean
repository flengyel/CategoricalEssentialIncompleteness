module

public import CategoricalEssentialIncompleteness.V46SyntaxArityCoproduct

/-! # Constructors of the joint term and formula polynomial

A morphism out of the coproduct of the term and formula inputs is
determined by the variable, each function and predicate symbol, equality,
negation, implication, and quantification.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable (V : D) (σ π : ℕ → D) (X : D × D) {d : ℕ} {Y : D}

abbrev termInputs (d : ℕ) := (SyntaxPolynomial.termExpression V σ d).eval.obj X
abbrev formulaInputs (d : ℕ) := (SyntaxPolynomial.formulaExpression V π d).eval.obj X
abbrev allInputs (d : ℕ) := termInputs V σ X d ⨿ formulaInputs V π X d

def nativeMonomial : Constructor d → D
  | .variable => V
  | .function n => symbol X σ n
  | .equality => X.1 ⨯ X.1
  | .relation n => symbol X π n
  | .negation => X.2
  | .implication => X.2 ⨯ X.2
  | .quantification => V ⨯ X.2

def nativeConstructor : (t : Constructor d) → nativeMonomial V σ π X t ⟶ allInputs V σ π X d
  | .variable => coprod.inl ≫ coprod.inl
  | .function n => includeSymbol X σ d n (by omega) ≫ coprod.inr ≫ coprod.inl
  | .equality => coprod.inl ≫ coprod.inl ≫ coprod.inl ≫ coprod.inl ≫ coprod.inr
  | .relation n => includeSymbol X π d n (by omega) ≫ coprod.inr ≫ coprod.inl ≫ coprod.inl ≫ coprod.inl ≫ coprod.inr
  | .negation => coprod.inr ≫ coprod.inl ≫ coprod.inl ≫ coprod.inr
  | .implication => coprod.inr ≫ coprod.inl ≫ coprod.inr
  | .quantification => coprod.inr ≫ coprod.inr

def fromNativeConstructors (f : ∀ t : Constructor d, nativeMonomial V σ π X t ⟶ Y) : allInputs V σ π X d ⟶ Y :=
  coprod.desc (coprod.desc (f .variable) (fromSymbols X σ d (fun n hn => f (.function ⟨n, by omega⟩))))
    (coprod.desc (coprod.desc (coprod.desc (coprod.desc (f .equality)
      (fromSymbols X π d (fun n hn => f (.relation ⟨n, by omega⟩)))) (f .negation)) (f .implication)) (f .quantification))

@[reassoc] theorem nativeConstructor_desc (t : Constructor d) (f : ∀ k : Constructor d, nativeMonomial V σ π X k ⟶ Y) :
    nativeConstructor V σ π X t ≫ fromNativeConstructors V σ π X f = f t := by
  cases t <;> simp only [nativeConstructor, fromNativeConstructors, Category.assoc, coprod.inl_desc,
    coprod.inr_desc, includeSymbol_fromSymbols]

theorem nativeConstructor_ext (f g : allInputs V σ π X d ⟶ Y)
    (h : ∀ t : Constructor d, nativeConstructor V σ π X t ≫ f = nativeConstructor V σ π X t ≫ g) : f = g := by
  apply coprod.hom_ext
  · apply coprod.hom_ext
    · have he := h .variable
      simp only [nativeConstructor, Category.assoc] at he
      exact he
    · apply symbolSum_ext
      intro n hn
      have he := h (.function ⟨n,by omega⟩)
      simp only [nativeConstructor, Category.assoc] at he
      exact he
  · apply coprod.hom_ext
    · apply coprod.hom_ext
      · apply coprod.hom_ext
        · apply coprod.hom_ext
          · have he := h .equality
            simp only [nativeConstructor, Category.assoc] at he
            exact he
          · apply symbolSum_ext
            intro n hn
            have he := h (.relation ⟨n,by omega⟩)
            simp only [nativeConstructor, Category.assoc] at he
            exact he
        · have he := h .negation
          simp only [nativeConstructor, Category.assoc] at he
          exact he
      · have he := h .implication
        simp only [nativeConstructor, Category.assoc] at he
        exact he
    · have he := h .quantification
      simp only [nativeConstructor, Category.assoc] at he
      exact he

end CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
