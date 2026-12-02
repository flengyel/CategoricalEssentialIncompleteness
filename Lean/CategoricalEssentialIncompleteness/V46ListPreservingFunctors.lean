module

public import CategoricalEssentialIncompleteness.V46ReindexedListAlgebras

/-! # Functors preserving the chosen parameterized list objects -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v v' u u'
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
variable [Regular C] [FinitaryExtensive C] [Regular D] [FinitaryExtensive D]

/-- A functor preserves chosen list algebras when its comparison commutes
with both constructors at every alphabet. -/
structure PreservesListAlgebras (K : C ⥤ D) (L : (X : C) → StableListAlgebra X) (M : (Y : D) → StableListAlgebra Y) where
  compare (X : C) : ListAlgebra.FunctorComparison K (Iso.refl _) (L X).algebra (M (K.obj X)).algebra

namespace PreservesListAlgebras
variable {K : C ⥤ D} {L : (X : C) → StableListAlgebra X} {M : (Y : D) → StableListAlgebra Y}
variable (h : PreservesListAlgebras K L M)

def atIso {X : C} {Y : D} (e : K.obj X ≅ Y) : ListAlgebra.FunctorComparison K e (L X).algebra (M Y).algebra :=
  (Iso.refl_trans e) ▸ (h.compare X).relabel e (M Y)

local instance (Q : C) : Regular (Over Q) := RegularSlices.regular Q
local instance (Q : C) : FinitaryExtensive (Over Q) := RegularSlices.finitaryExtensive Q

def constant (L : (X : C) → StableListAlgebra X) (P : C) :
    PreservesListAlgebras (constantFamilyFunctor P) L (RuleStackPaths.sliceLists L P) where
  compare X := ListAlgebra.FunctorComparison.constantLists P X (L X) _

def pullback (L : (X : C) → StableListAlgebra X) {P Q : C} (g : Q ⟶ P) :
    PreservesListAlgebras (Over.pullback g) (RuleStackPaths.sliceLists L P) (RuleStackPaths.sliceLists L Q) where
  compare X := ListAlgebra.FunctorComparison.pullbackLists L g X _ _

end PreservesListAlgebras
end CategoricalEssentialIncompleteness.V46
