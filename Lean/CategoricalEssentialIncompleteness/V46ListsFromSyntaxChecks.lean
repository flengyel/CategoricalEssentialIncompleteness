/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ListsFromSyntax

/-! # Checks for the list construction of Appendix A.1 -/
@[expose] public section
noncomputable section

universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.ListsFromSyntaxChecks

variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {V : D} (F : NullaryPresentations V) (A P : D)

example (T : NullarySyntaxAlgebra.Algebra V ((⊤_ D) ⨿ A))
    (h : IsInitial T)
    (hP : ∀ Q : D, IsInitial (SyntaxPolynomial.algebraWithParameters
      (SyntaxPolynomial.termExpression V (fun _ => ⊥_ D) 0)
      (SyntaxPolynomial.formulaExpression V (fun _ => (⊤_ D) ⨿ A) 0) T Q)) :
    StableListAlgebra A := ListsFromSyntax.stable (V := V) ⟨T, h, hP⟩

example : StableListAlgebra A := F.lists A

example : IsInitial (F.lists A).algebra.asAlgebra := (F.lists A).initial

example : IsInitial ((F.lists A).algebra.withParameters P).asAlgebra :=
  (F.lists A).stable P

example : IsIso (coprod.desc (F.lists A).algebra.nil (F.lists A).algebra.cons) :=
  Endofunctor.Algebra.Initial.str_isIso (F.lists A).initial

example (S : ListsFromSyntax.AtomSyntax V ((⊤_ D) ⨿ A)) :
    Mono (ListsFromSyntax.wordEvaluation S).inclusion := by
  exact equalizer.ι_mono (f := ((ListsFromSyntax.wordEvaluation S).toAlgebra
    (ListsFromSyntax.raw (ListsFromSyntax.baseTags A) S.algebra).asAlgebra).f)
    (g := 𝟙 S.algebra.a.2)

example (S : ListsFromSyntax.AtomSyntax V ((⊤_ D) ⨿ A)) :
    (ListsFromSyntax.algebra S).nil ≫ (ListsFromSyntax.wordEvaluation S).inclusion =
      coprod.inl ≫ NullarySyntaxAlgebra.atomConstructor S.algebra :=
  ListsFromSyntax.nil_formula S

example (S : ListsFromSyntax.AtomSyntax V ((⊤_ D) ⨿ A)) :
    (ListsFromSyntax.algebra S).cons ≫ (ListsFromSyntax.wordEvaluation S).inclusion =
      prod.map (coprod.inr ≫ NullarySyntaxAlgebra.atomConstructor S.algebra) (ListsFromSyntax.wordEvaluation S).inclusion ≫
        NullarySyntaxAlgebra.implicationConstructor S.algebra :=
  ListsFromSyntax.cons_formula S

example (B : ListAlgebra (constantFamily P A)) :
    ∃! f : constantFamily P (F.lists A).algebra.carrier ⟶ B.carrier,
      ((F.lists A).algebra.withParameters P).nil ≫ f = B.nil ∧
      ((F.lists A).algebra.withParameters P).cons ≫ f =
        prod.map (𝟙 (constantFamily P A)) f ≫ B.cons :=
  ⟨(F.lists A).foldWithParameters P B,
    ⟨(F.lists A).foldWithParameters_nil P B, (F.lists A).foldWithParameters_cons P B⟩,
    fun f hf => (F.lists A).foldWithParameters_unique P B f hf.1 hf.2⟩

#print axioms ListsFromSyntax.stable
#print axioms NullaryPresentations.lists

end CategoricalEssentialIncompleteness.V46.ListsFromSyntaxChecks
