module

public import CategoricalEssentialIncompleteness.V46ListFormulaRecognition

/-! # Recognition and universal property of the encoded lists in Appendix A.1 -/

@[expose] public section
noncomputable section
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.ListFormulaRecognitionChecks
open ListFormulaRecognition
open NullarySyntaxAlgebra
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {V A : D} (S : ListsFromSyntax.AtomSyntax V ((⊤_ D) ⨿ A))

example : V ≅ S.algebra.a.1 := variableIso S
example : IsPullback (letter S) (𝟙 A) (alpha S) coprod.inr := letterFiber S
example : IsPullback (encode S) (terminal.from _) (beta S) (Two.point true) := trueFiber S
example : IsPullback (prod.map (letter S) (encode S)) (ListsFromSyntax.algebra S).cons
    (implicationConstructor S.algebra) (encode S) := implicationFiber S
example : implicationConstructor S.algebra ≫ beta S =
    Two.binary Bool.and (prod.fst ≫ alpha S ≫ letterTest A) (prod.snd ≫ beta S) := implication_beta S

example (B : ListAlgebra A) (h : Word S ⟶ B.carrier)
    (hz : (ListsFromSyntax.algebra S).nil ≫ h = B.nil)
    (hc : (ListsFromSyntax.algebra S).cons ≫ h = prod.map (𝟙 A) h ≫ B.cons) :
    extend S B.nil h = evaluate S B := extend_unique S B h hz hc

example (P : D) : IsInitial ((ListsFromSyntax.algebra S).withParameters P).asAlgebra :=
  ListsFromSyntax.isInitialOver S P

#print axioms ListFormulaRecognition.letterFiber
#print axioms ListFormulaRecognition.trueFiber
#print axioms ListFormulaRecognition.implicationFiber
#print axioms ListFormulaRecognition.extend_unique

end CategoricalEssentialIncompleteness.V46.ListFormulaRecognitionChecks
