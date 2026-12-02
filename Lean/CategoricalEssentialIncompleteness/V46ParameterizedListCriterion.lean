module

public import CategoricalEssentialIncompleteness.V46SyntaxFromParameterizedLists
public import CategoricalEssentialIncompleteness.V46ListsFromSyntax

/-! # The two directions of the list criterion in Appendix A.1 -/

@[expose] public section
noncomputable section
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]

/-- For a fixed variable object, parameterized lists for every object
are equivalent to stable syntax for nullary predicates indexed by a
distinguished point and an arbitrary object of letters. -/
theorem parameterizedLists_iff_nullarySyntax (V : D) :
    (∀ A : D, Nonempty (StableListAlgebra A)) ↔
    (∀ A : D, Nonempty (ListsFromSyntax.AtomSyntax V ((⊤_ D) ⨿ A))) := by
  constructor
  · intro h A
    let L := fun X => (h X).some
    let σ := fun _ : ℕ => ⊥_ D
    let π := fun _ : ℕ => (⊤_ D) ⨿ A
    exact ⟨⟨TwoSortedSyntaxRules.syntaxAlgebra L V σ π 0, TwoSortedSyntaxRules.syntaxInitial L V σ π 0,
      TwoSortedSyntaxRules.syntaxStable L V σ π 0⟩⟩
  · intro h A
    exact (h A).map ListsFromSyntax.stable

end CategoricalEssentialIncompleteness.V46
