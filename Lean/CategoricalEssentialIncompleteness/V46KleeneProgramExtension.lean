/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleenePrintedProgramCategory
public import CategoricalEssentialIncompleteness.V46SyntacticExtension
public import CategoricalEssentialIncompleteness.RestrictionFunctorEquivalences

/-! # Extension of the arithmetic theory on equivalence classes of programs

Appendix D uses the same program index at the source and the target of the
quotient functor. The two translations between histories and equational
programs induce a commuting square on these quotients.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.RestrictionCategory
open FailureOfComposition FailureOfComposition.TypedProgramCategory FailureOfComposition.UniformIndexQuotient
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.ProgramClasses
open PrintedObjectCoding

variable (T T' : ArithmeticTheory) [𝗣𝗔 ⪯ T] [𝗣𝗔 ⪯ T'] [T ⪯ T']

def extendClass : NativeQuotient T → NativeQuotient T' :=
  Quotient.map id (fun _ _ h => WeakerThan.pbl (𝓢 := T) (𝓣 := T') h)

theorem extension_class (e : ℕ) : extendClass T T' (nativeClass T e)=nativeClass T' e := rfl

theorem extension_comparison (u : NativeQuotient T) :
    programEquiv T' (extendClass T T' u)=SyntacticExtension.programMap T T' (programEquiv T u) := by
  induction u using Quotient.inductionOn with
  | _ e => rfl

def extension : NormalizedCategory T ⥤ NormalizedCategory T' where
  obj X := (show NormalizedCategory T' from X)
  map f := ⟨(SyntacticExtension.functor T T').map (X := omegaObject T) (Y := omegaObject T) f.hom⟩
  map_id _ := by
    apply InducedCategory.hom_ext
    exact (SyntacticExtension.functor T T').map_id (omegaObject T)
  map_comp f g := by
    apply InducedCategory.hom_ext
    exact (SyntacticExtension.functor T T').map_comp f.hom g.hom

theorem extension_arrow (X Y : NormalizedCategory T) (e : ℕ) :
    (extension T T').map (arrow T X Y e)=arrow T' X Y e := by
  apply (homProgramEquiv T' X Y).injective
  change SyntacticExtension.programMap T T' (classOf T (toHistory e))=classOf T' (toHistory e)
  rfl

/-- Every target morphism lifts with its chosen numerical representative. -/
theorem extension_surjective (X Y : NormalizedCategory T) :
    Function.Surjective ((extension T T').map (X:=X) (Y:=Y)) := by
  intro f
  obtain ⟨e,he⟩ := Quotient.exists_rep ((homEquiv T' X Y) f)
  refine ⟨arrow T X Y e,(extension_arrow T T' X Y e).trans ?_⟩
  apply (homEquiv T' X Y).injective
  simpa only [arrow,Equiv.apply_symm_apply] using (show nativeClass T' e=homEquiv T' X Y f from he)

theorem extension_restriction : PreservesRestriction (extension T T') :=
  fun f => InducedCategory.hom_ext (SyntacticExtension.map_restriction T T' f.hom)

theorem extendClass_trans (T'' : ArithmeticTheory) [𝗣𝗔 ⪯ T''] [T' ⪯ T''] (u : NativeQuotient T) :
    let : T ⪯ T'' := WeakerThan.trans (inferInstance : T ⪯ T') (inferInstance : T' ⪯ T'')
    extendClass T' T'' (extendClass T T' u)=extendClass T T'' u := by
  induction u using Quotient.inductionOn with
  | _ e => rfl

end CategoricalEssentialIncompleteness.V46.KleeneEquational.ProgramClasses
