/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46NullaryPresentationAdjunction
public import CategoricalEssentialIncompleteness.V46CategoricalSubstitution
public import CategoricalEssentialIncompleteness.V46NullarySyntaxAlgebraHom
public import CategoricalEssentialIncompleteness.V46ArithmeticIndexedFibersSlices
public import CategoricalEssentialIncompleteness.V46FiniteSortPolynomials

/-! # Lists encoded by implications of propositional atoms

Appendix A.1 uses the distinguished atom as the empty list and implication
with a letter as antecedent as the list constructor. A formula evaluates to
a letter or to a value in the target list algebra. Evaluation back into the
formula algebra normalizes a formula to an encoded list. Its fixed formulas
carry the initial list algebra. The comparison of the evaluating folds in
each parameter slice gives initiality against arbitrary families.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.ListsFromSyntax

section Split
variable {D : Type u} [Category.{v} D] [HasFiniteLimits D] [HasFiniteCoproducts D]
variable {A : D}
abbrev Alg (A : D) := Endofunctor.Algebra (listFunctor A)

def nil (B : Alg A) : ⊤_ D ⟶ B.a := coprod.inl ≫ B.str
def cons (B : Alg A) : A ⨯ B.a ⟶ B.a := coprod.inr ≫ B.str

@[simp, reassoc] theorem nil_asAlgebra (L : ListAlgebra A) : nil L.asAlgebra = L.nil :=
  coprod.inl_desc _ _
@[simp, reassoc] theorem cons_asAlgebra (L : ListAlgebra A) : cons L.asAlgebra = L.cons :=
  coprod.inr_desc _ _

@[reassoc] theorem hom_nil {B C : Alg A} (f : B ⟶ C) : nil B ≫ f.f = nil C := by
  have h := congrArg (fun k => coprod.inl ≫ k) f.h
  simpa [nil, listFunctor, Category.assoc] using h.symm

@[reassoc] theorem hom_cons {B C : Alg A} (f : B ⟶ C) :
    cons B ≫ f.f = prod.map (𝟙 A) f.f ≫ cons C := by
  have h := congrArg (fun k => coprod.inr ≫ k) f.h
  simpa [cons, listFunctor, Category.assoc] using h.symm

def hom {B C : Alg A} (f : B.a ⟶ C.a) (hz : nil B ≫ f = nil C)
    (hs : cons B ≫ f = prod.map (𝟙 A) f ≫ cons C) : B ⟶ C where
  f := f
  h := by
    apply coprod.hom_ext
    · simpa [nil, listFunctor, Category.assoc] using hz.symm
    · simpa [cons, listFunctor, Category.assoc] using hs.symm

/-- Evaluation in every list algebra, natural in its two constructors. -/
structure Evaluation (R : Alg A) where
  toAlgebra (B : Alg A) : R ⟶ B
  natural {B C : Alg A} (f : B ⟶ C) : toAlgebra B ≫ f = toAlgebra C

namespace Evaluation
variable {R : Alg A} (e : Evaluation R)

/-- The formulas fixed by evaluation back into their own constructors. -/
def fixed : D := equalizer (e.toAlgebra R).f (𝟙 R.a)

def inclusion : e.fixed ⟶ R.a := equalizer.ι _ _

@[reassoc] theorem inclusion_fixed : e.inclusion ≫ (e.toAlgebra R).f = e.inclusion := by
  simpa [inclusion] using equalizer.condition (e.toAlgebra R).f (𝟙 R.a)

def retract : R.a ⟶ e.fixed :=
  equalizer.lift (e.toAlgebra R).f (by
    have h := congrArg Endofunctor.Algebra.Hom.f (e.natural (e.toAlgebra R))
    simpa using h)

@[simp, reassoc] theorem retract_inclusion : e.retract ≫ e.inclusion = (e.toAlgebra R).f :=
  equalizer.lift_ι _ _

@[simp, reassoc] theorem inclusion_retract : e.inclusion ≫ e.retract = 𝟙 e.fixed := by
  unfold inclusion
  apply (cancel_mono (equalizer.ι (e.toAlgebra R).f (𝟙 R.a))).mp
  change (e.inclusion ≫ e.retract) ≫ e.inclusion = 𝟙 _ ≫ e.inclusion
  rw [Category.assoc, retract_inclusion, inclusion_fixed, Category.id_comp]

def listAlgebra : ListAlgebra A where
  carrier := e.fixed
  nil := nil R ≫ e.retract
  cons := prod.map (𝟙 A) e.inclusion ≫ cons R ≫ e.retract

def inclusionHom : e.listAlgebra.asAlgebra ⟶ R := hom e.inclusion (by
  rw [nil_asAlgebra]
  change (nil R ≫ e.retract) ≫ e.inclusion = nil R
  rw [Category.assoc, retract_inclusion, hom_nil]) (by
  rw [cons_asAlgebra]
  change (prod.map (𝟙 A) e.inclusion ≫ cons R ≫ e.retract) ≫ e.inclusion =
    prod.map (𝟙 A) e.inclusion ≫ cons R
  simp only [Category.assoc, retract_inclusion, hom_cons, prod.map_map_assoc,
    Category.id_comp, inclusion_fixed])

def retractHom : R ⟶ e.listAlgebra.asAlgebra := hom e.retract (by
  simp [listAlgebra]) (by
  rw [cons_asAlgebra]
  change cons R ≫ e.retract =
    prod.map (𝟙 A) e.retract ≫ prod.map (𝟙 A) e.inclusion ≫ cons R ≫ e.retract
  rw [prod.map_map_assoc, retract_inclusion, Category.id_comp, ← hom_cons_assoc]
  have h : (e.toAlgebra R).f ≫ e.retract = e.retract := by
    rw [← retract_inclusion, Category.assoc, inclusion_retract, Category.comp_id]
  rw [h])

/-- A splitting of the natural endomorphism of the evaluating algebra
gives the initial list algebra. This statement also applies in a slice. -/
def initialOfSplit {L : Alg A} (i : L ⟶ R) (r : R ⟶ L)
    (hir : i ≫ r = 𝟙 L) (hri : r ≫ i = e.toAlgebra R) : IsInitial L :=
  IsInitial.ofUniqueHom (fun B => i ≫ e.toAlgebra B) (by
    intro B f
    have h := e.natural (r ≫ f)
    rw [← hri] at h
    calc
      f = i ≫ ((r ≫ i) ≫ (r ≫ f)) := by simp [← Category.assoc, hir]
      _ = i ≫ e.toAlgebra B := by rw [h])

def initial : IsInitial e.listAlgebra.asAlgebra :=
  initialOfSplit e (inclusionHom e) (retractHom e)
    (Endofunctor.Algebra.ext (inclusion_retract e))
    (Endofunctor.Algebra.ext (retract_inclusion e))

end Evaluation
end Split

section Decode
open NullarySyntaxAlgebra
open ArithmeticIndexedFibers (productSumIsColimit)

variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {A B X Y Z : D}

def cases (f : A ⨯ X ⟶ Y) (g : B ⨯ X ⟶ Y) : (A ⨿ B) ⨯ X ⟶ Y :=
  BinaryCofan.IsColimit.desc (productSumIsColimit A B X) f g

@[reassoc] theorem left_cases (f : A ⨯ X ⟶ Y) (g : B ⨯ X ⟶ Y) :
    prod.map coprod.inl (𝟙 X) ≫ cases f g = f :=
  BinaryCofan.IsColimit.inl_desc (productSumIsColimit A B X) f g

@[reassoc] theorem right_cases (f : A ⨯ X ⟶ Y) (g : B ⨯ X ⟶ Y) :
    prod.map coprod.inr (𝟙 X) ≫ cases f g = g :=
  BinaryCofan.IsColimit.inr_desc (productSumIsColimit A B X) f g

theorem case_ext {f g : (A ⨿ B) ⨯ X ⟶ Y}
    (hl : prod.map coprod.inl (𝟙 X) ≫ f = prod.map coprod.inl (𝟙 X) ≫ g)
    (hr : prod.map coprod.inr (𝟙 X) ≫ f = prod.map coprod.inr (𝟙 X) ≫ g) : f = g :=
  BinaryCofan.IsColimit.hom_ext (productSumIsColimit A B X) hl hr

def emptyValue (B : Alg A) (Z : D) : Z ⟶ B.a := terminal.from Z ≫ nil B

@[reassoc] theorem comp_empty (B : Alg A) (f : X ⟶ Y) :
    f ≫ emptyValue B Y = emptyValue B X := by
  simp [emptyValue]

@[reassoc] theorem empty_hom {B C : Alg A} (f : B ⟶ C) :
    emptyValue B X ≫ f.f = emptyValue C X := by
  simp [emptyValue, hom_nil, Category.assoc]

/-- A formula tagged as a letter has the empty list as its default value. -/
def value (B : Alg A) : A ⨿ B.a ⟶ B.a := coprod.desc (emptyValue B A) (𝟙 B.a)

@[reassoc] theorem value_hom {B C : Alg A} (f : B ⟶ C) :
    value B ≫ f.f = coprod.map (𝟙 A) f.f ≫ value C := by
  apply coprod.hom_ext <;> simp [value, empty_hom]

def step (B : Alg A) : (A ⨿ B.a) ⨯ B.a ⟶ B.a :=
  cases (cons B) (emptyValue B _)

@[reassoc] theorem step_left (B : Alg A) :
    prod.map coprod.inl (𝟙 B.a) ≫ step B = cons B := left_cases _ _
@[reassoc] theorem step_right (B : Alg A) :
    prod.map coprod.inr (𝟙 B.a) ≫ step B = emptyValue B _ := right_cases _ _

theorem pre_left {A' B' X' : D} (a : A ⟶ A') (b : B ⟶ B') (x : X ⟶ X') :
    prod.map coprod.inl (𝟙 X) ≫ prod.map (coprod.map a b) x =
      prod.map a x ≫ prod.map coprod.inl (𝟙 X') := by
  simp [prod.map_map]

theorem pre_right {A' B' X' : D} (a : A ⟶ A') (b : B ⟶ B') (x : X ⟶ X') :
    prod.map coprod.inr (𝟙 X) ≫ prod.map (coprod.map a b) x =
      prod.map b x ≫ prod.map coprod.inr (𝟙 X') := by
  simp [prod.map_map]

@[reassoc] theorem step_hom {B C : Alg A} (f : B ⟶ C) :
    step B ≫ f.f = prod.map (coprod.map (𝟙 A) f.f) f.f ≫ step C := by
  apply case_ext
  · rw [step_left_assoc, ← Category.assoc, pre_left, Category.assoc, step_left, hom_cons]
  · rw [step_right_assoc, ← Category.assoc, pre_right, Category.assoc, step_right, empty_hom,
      comp_empty]

def imply (B : Alg A) : (A ⨿ B.a) ⨯ (A ⨿ B.a) ⟶ A ⨿ B.a :=
  prod.map (𝟙 _) (value B) ≫ step B ≫ coprod.inr

theorem imply_hom {B C : Alg A} (f : B ⟶ C) :
    imply B ≫ coprod.map (𝟙 A) f.f =
      prod.map (coprod.map (𝟙 A) f.f) (coprod.map (𝟙 A) f.f) ≫ imply C := by
  simp only [imply, Category.assoc, coprod.inr_map]
  rw [← Category.assoc (step B), step_hom, Category.assoc]
  simp only [← Category.assoc, prod.map_map, Category.id_comp, Category.comp_id, value_hom]

variable {E V K : D}
variable (tags : K ≅ (⊤_ D) ⨿ A)

def atom (B : Alg A) : K ⟶ A ⨿ B.a :=
  tags.hom ≫ coprod.desc (nil B ≫ coprod.inr) coprod.inl

theorem atom_hom {B C : Alg A} (f : B ⟶ C) :
    atom tags B ≫ coprod.map (𝟙 A) f.f = atom tags C := by
  unfold atom
  rw [Category.assoc]
  congr 1
  apply coprod.hom_ext <;> simp [Category.assoc, hom_nil_assoc]

def interpretation (B : Alg A) : AlgebraWithEmpty E V K where
  a := (⊤_ D, A ⨿ B.a)
  str := (terminal.from _,
    coprod.desc (coprod.desc (coprod.desc
      (coprod.desc (emptyValue B _ ≫ coprod.inr) (prod.fst ≫ atom tags B))
      (emptyValue B _ ≫ coprod.inr)) (imply B)) (emptyValue B _ ≫ coprod.inr))

theorem interp_equality (B : Alg A) :
    equalityConstructor (interpretation (E := E) (V := V) tags B) = emptyValue B _ ≫ coprod.inr := by
  simp [equalityConstructor, interpretation, SyntaxPolynomial.jointFunctor,
    SyntaxPolynomial.formulaExpression, SyntaxPolynomial.eval, SyntaxPolynomial.productFunctor,
    SyntaxPolynomial.power, SyntaxPolynomial.sumFunctor]

theorem interp_atom (B : Alg A) :
    atomConstructor (interpretation (E := E) (V := V) tags B) = atom tags B := by
  simp [atomConstructor, interpretation, SyntaxPolynomial.jointFunctor,
    SyntaxPolynomial.formulaExpression, SyntaxPolynomial.constructors, SyntaxPolynomial.eval,
    SyntaxPolynomial.productFunctor, SyntaxPolynomial.power, SyntaxPolynomial.sumFunctor]

theorem interp_negation (B : Alg A) :
    negationConstructor (interpretation (E := E) (V := V) tags B) = emptyValue B _ ≫ coprod.inr := by
  simp [negationConstructor, interpretation, SyntaxPolynomial.jointFunctor,
    SyntaxPolynomial.formulaExpression, SyntaxPolynomial.eval, SyntaxPolynomial.productFunctor,
    SyntaxPolynomial.power, SyntaxPolynomial.sumFunctor]

theorem interp_implication (B : Alg A) :
    implicationConstructor (interpretation (E := E) (V := V) tags B) = imply B := by
  simp [implicationConstructor, interpretation, SyntaxPolynomial.jointFunctor,
    SyntaxPolynomial.formulaExpression, SyntaxPolynomial.eval, SyntaxPolynomial.productFunctor,
    SyntaxPolynomial.power, SyntaxPolynomial.sumFunctor]

theorem interp_quantifier (B : Alg A) :
    quantifierConstructor (interpretation (E := E) (V := V) tags B) = emptyValue B _ ≫ coprod.inr := by
  simp [quantifierConstructor, interpretation, SyntaxPolynomial.jointFunctor,
    SyntaxPolynomial.formulaExpression, SyntaxPolynomial.eval, SyntaxPolynomial.productFunctor,
    SyntaxPolynomial.power, SyntaxPolynomial.sumFunctor]

def interpretationHom (hE : IsInitial E) {B C : Alg A} (f : B ⟶ C) :
    interpretation (V := V) tags B ⟶ interpretation (E := E) tags C :=
  homOfConstructorsOfInitial hE (𝟙 _, coprod.map (𝟙 A) f.f)
    (terminalIsTerminal.hom_ext _ _)
    (by rw [interp_equality, interp_equality]; simp [Category.assoc, empty_hom_assoc, comp_empty_assoc])
    (by rw [interp_atom, interp_atom, atom_hom])
    (by rw [interp_negation, interp_negation]; simp [Category.assoc, empty_hom_assoc, comp_empty_assoc])
    (by rw [interp_implication, interp_implication]; exact imply_hom f)
    (by rw [interp_quantifier, interp_quantifier]; simp [Category.assoc, empty_hom_assoc, comp_empty_assoc])

variable (S : AlgebraWithEmpty E V K) (hS : IsInitial S)

/-- The list constructors on all formulas, before taking the subobject of encoded lists. -/
def raw : ListAlgebra A where
  carrier := S.a.2
  nil := coprod.inl ≫ tags.inv ≫ atomConstructor S
  cons := prod.map (coprod.inr ≫ tags.inv ≫ atomConstructor S) (𝟙 _) ≫ implicationConstructor S

/-- A bare letter stays in the left summand. A computed list value lies in the right summand. -/
def tagged (B : Alg A) : S.a.2 ⟶ A ⨿ B.a :=
  (hS.to (interpretation tags B)).f.2

@[reassoc] theorem atom_tagged (B : Alg A) :
    atomConstructor S ≫ tagged tags S hS B = atom tags B := by
  exact (hom_atom (hS.to (interpretation tags B))).trans (interp_atom tags B)

@[reassoc] theorem implication_tagged (B : Alg A) :
    implicationConstructor S ≫ tagged tags S hS B =
      prod.map (tagged tags S hS B) (tagged tags S hS B) ≫ imply B := by
  exact (hom_implication (hS.to (interpretation tags B))).trans
    (congrArg (_ ≫ ·) (interp_implication tags B))

def evaluate (B : Alg A) : (raw tags S).asAlgebra ⟶ B :=
  hom (tagged tags S hS B ≫ value B) (by
    simp [raw, Category.assoc, atom_tagged_assoc, atom, value]) (by
    rw [cons_asAlgebra]
    change (prod.map (coprod.inr ≫ tags.inv ≫ atomConstructor S) (𝟙 S.a.2) ≫
      implicationConstructor S) ≫ tagged tags S hS B ≫ value B =
      prod.map (𝟙 A) (tagged tags S hS B ≫ value B) ≫ cons B
    simp only [Category.assoc, implication_tagged_assoc, imply, coprod.inr_desc, value,
      Category.comp_id, prod.map_map_assoc, Category.id_comp, atom_tagged, atom,
      Iso.inv_hom_id_assoc, coprod.inr_desc]
    rw [← step_left B, prod.map_map_assoc]
    simp)


def evaluation (hE : IsInitial E) : Evaluation (raw tags S).asAlgebra where
  toAlgebra := evaluate tags S hS
  natural {B C} f := by
    have h := congrArg (fun k => k.f.2)
      (hS.hom_ext ((hS.to (interpretation tags B)) ≫ interpretationHom (V := V) tags hE f)
        (hS.to (interpretation tags C)))
    change tagged tags S hS B ≫ coprod.map (𝟙 A) f.f = tagged tags S hS C at h
    apply Endofunctor.Algebra.ext
    change (tagged tags S hS B ≫ value B) ≫ f.f = tagged tags S hS C ≫ value C
    rw [Category.assoc, value_hom, ← Category.assoc, h]

end Decode

section Parameters
open NullarySyntaxAlgebra
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {V A : D}
/-- The term and formula algebra for nullary atoms, with its initiality in each slice. -/
structure AtomSyntax (V X : D) where
  algebra : NullarySyntaxAlgebra.Algebra V X
  initial : IsInitial algebra
  stable (P : D) : IsInitial (SyntaxPolynomial.algebraWithParameters
    (SyntaxPolynomial.termExpression V (fun _ => ⊥_ D) 0)
    (SyntaxPolynomial.formulaExpression V (fun _ => X) 0) algebra P)

variable (S : AtomSyntax V ((⊤_ D) ⨿ A))

abbrev baseTags (A : D) := Iso.refl ((⊤_ D) ⨿ A)

def wordEvaluation := evaluation (baseTags A) S.algebra S.initial initialIsInitial

/-- The initial list algebra of formulas over the distinguished atom and the letters. -/
def algebra : ListAlgebra A := (wordEvaluation S).listAlgebra

def isInitial : IsInitial (algebra S).asAlgebra := (wordEvaluation S).initial

/-- The inclusion sends the empty list to the distinguished propositional atom. -/
theorem nil_formula :
    (algebra S).nil ≫ (wordEvaluation S).inclusion =
      coprod.inl ≫ (atomConstructor S.algebra) := by
  have h := hom_nil (wordEvaluation S).inclusionHom
  simp only [nil_asAlgebra, raw, baseTags, Iso.refl_inv, Category.id_comp] at h
  exact h

/-- Under the inclusion, the cons of a letter and a list is their encoded implication. -/
theorem cons_formula :
    (algebra S).cons ≫ (wordEvaluation S).inclusion =
      prod.map (coprod.inr ≫ (atomConstructor S.algebra)) (wordEvaluation S).inclusion ≫
        (implicationConstructor S.algebra) := by
  have h := hom_cons (wordEvaluation S).inclusionHom
  simp only [cons_asAlgebra, raw, baseTags, Iso.refl_inv, Category.id_comp, prod.map_map_assoc] at h
  erw [Category.comp_id (wordEvaluation S).inclusionHom.f] at h
  exact h

variable (P : D)
local instance : Regular (Over P) := RegularSlices.regular P
local instance : FinitaryExtensive (Over P) := RegularSlices.finitaryExtensive P
local instance : PreservesFiniteCoproducts (constantFamilyFunctor P) :=
  FiniteSorts.constant_preservesFiniteCoproducts P

local notation "K" => constantFamilyFunctor P

def unitIso : ⊤_ (Over P) ≅ (K).obj (⊤_ D) where
  hom := constantUnitComparison P
  inv := terminal.from _
  hom_inv_id := terminalIsTerminal.hom_ext _ _
  inv_hom_id := by apply constantFamily_hom_ext; exact terminalIsTerminal.hom_ext _ _

def sumIso (X Y : D) : (K).obj X ⨿ (K).obj Y ≅ (K).obj (X ⨿ Y) :=
  asIso (coprodComparison K X Y)

@[reassoc] theorem sum_left (X Y : D) :
    coprod.inl ≫ (sumIso P X Y).hom = (K).map coprod.inl := coprodComparison_inl _
@[reassoc] theorem sum_right (X Y : D) :
    coprod.inr ≫ (sumIso P X Y).hom = (K).map coprod.inr := coprodComparison_inr _

def tagsOver (A : D) : (K).obj ((⊤_ D) ⨿ A) ≅ (⊤_ (Over P)) ⨿ (K).obj A :=
  (sumIso P _ _).symm ≪≫ coprod.mapIso (unitIso P).symm (Iso.refl _)

@[reassoc] theorem tagsOver_left (A : D) :
    coprod.inl ≫ (tagsOver P A).inv = (unitIso P).hom ≫ (K).map coprod.inl := by
  simp [tagsOver, sum_left]

@[reassoc] theorem tagsOver_right (A : D) :
    coprod.inr ≫ (tagsOver P A).inv = (K).map coprod.inr := by
  simp [tagsOver, sum_right]

@[reassoc] theorem map_left_tags (A : D) :
    (K).map (coprod.inl : ⊤_ D ⟶ (⊤_ D) ⨿ A) ≫ (tagsOver P A).hom =
      (unitIso P).inv ≫ coprod.inl := by
  apply (cancel_mono (tagsOver P A).inv).mp
  simp [Category.assoc, tagsOver_left]

@[reassoc] theorem map_right_tags (A : D) :
    (K).map (coprod.inr : A ⟶ (⊤_ D) ⨿ A) ≫ (tagsOver P A).hom = coprod.inr := by
  apply (cancel_mono (tagsOver P A).inv).mp
  simp [Category.assoc, tagsOver_right]

omit [FinitaryExtensive D] in
@[reassoc] theorem nil_over (T : ListAlgebra A) :
    (T.withParameters P).nil = (unitIso P).hom ≫ (K).map T.nil := by
  apply constantFamily_hom_ext
  simp [ListAlgebra.withParameters, unitIso, constantUnitComparison, constantFamilyFunctor]

omit [FinitaryExtensive D] in
@[reassoc] theorem cons_over (T : ListAlgebra A) :
    (T.withParameters P).cons = constantProductComparison P A T.carrier ≫ (K).map T.cons := by
  apply constantFamily_hom_ext
  simp [ListAlgebra.withParameters, constantProductComparison, constantFamilyFunctor]

def homOver {T U : ListAlgebra A} (f : T.asAlgebra ⟶ U.asAlgebra) :
    (T.withParameters P).asAlgebra ⟶ (U.withParameters P).asAlgebra :=
  hom ((K).map f.f) (by
    have hn := hom_nil f
    simp only [nil_asAlgebra] at hn ⊢
    rw [nil_over, nil_over, Category.assoc, ← Functor.map_comp, hn]) (by
    have hc := hom_cons f
    simp only [cons_asAlgebra] at hc ⊢
    rw [cons_over, cons_over, Category.assoc, ← Functor.map_comp, hc, Functor.map_comp]
    have hn := constantProductComparison_natural (P := P) (X := A) (Y := T.carrier)
      (X' := A) (Y' := U.carrier) (𝟙 A) f.f
    rw [CategoryTheory.Functor.map_id] at hn
    have he := congrArg (· ≫ (K).map U.cons) hn.symm
    dsimp only [ListAlgebra.asAlgebra, ListAlgebra.withParameters, constantFamilyFunctor] at he ⊢
    simpa only [Category.assoc] using he)

section Constructors
variable {V' X : D} (B : NullarySyntaxAlgebra.Algebra V' X)

abbrev parameterAlgebra (B : NullarySyntaxAlgebra.Algebra V' X) (Q : D) :=
  SyntaxPolynomial.algebraWithParameters
    (SyntaxPolynomial.termExpression V' (fun _ => ⊥_ D) 0)
    (SyntaxPolynomial.formulaExpression V' (fun _ => X) 0) B Q

private theorem formula_structure :
    (parameterAlgebra B P).str.2 =
      coprod.desc (coprod.desc (coprod.desc (coprod.desc
        (SyntaxPolynomial.parameterComparison P B.a (SyntaxPolynomial.power .term 2) ≫
          (K).map (equalityConstructor B))
        (SyntaxPolynomial.parameterComparison P B.a
          (SyntaxPolynomial.constructors (fun _ => X) 0) ≫
          (K).map (coprod.inr ≫ coprod.inl ≫ coprod.inl ≫ coprod.inl ≫ B.str.2)))
        ((K).map (negationConstructor B)))
        (SyntaxPolynomial.parameterComparison P B.a (SyntaxPolynomial.power .formula 2) ≫
          (K).map (implicationConstructor B)))
        (SyntaxPolynomial.parameterComparison P B.a (.product (.coefficient V') .formula) ≫
          (K).map (quantifierConstructor B)) := by
  change SyntaxPolynomial.parameterComparison P B.a
      (.sum (.sum (.sum (.sum (SyntaxPolynomial.power .term 2)
        (SyntaxPolynomial.constructors (fun _ => X) 0)) .formula)
          (SyntaxPolynomial.power .formula 2)) (.product (.coefficient V') .formula)) ≫
      (K).map B.str.2 = _
  repeat' apply coprod.hom_ext
  all_goals
    simp only [SyntaxPolynomial.parameterComparison_inl_assoc,
      SyntaxPolynomial.parameterComparison_inr_assoc, coprod.inl_desc, coprod.inr_desc,
      ← (K).map_comp]
  all_goals try rfl
  all_goals simp only [SyntaxPolynomial.parameterComparison, Category.id_comp]
  all_goals rfl

theorem parameter_equality : equalityConstructor (parameterAlgebra B P) =
    constantProductComparison P B.a.1 B.a.1 ≫ (K).map (equalityConstructor B) := by
  simp only [equalityConstructor, formula_structure, coprod.inl_desc]
  simp [SyntaxPolynomial.parameterComparison, SyntaxPolynomial.power, SyntaxPolynomial.eval,
    SyntaxPolynomial.productFunctor, SyntaxPolynomial.withParameters]

theorem parameter_negation : negationConstructor (parameterAlgebra B P) =
    (K).map (negationConstructor B) := by
  simp only [negationConstructor, formula_structure, coprod.inl_desc, coprod.inr_desc]

theorem parameter_implication : implicationConstructor (parameterAlgebra B P) =
    constantProductComparison P B.a.2 B.a.2 ≫ (K).map (implicationConstructor B) := by
  simp only [implicationConstructor, formula_structure, coprod.inl_desc, coprod.inr_desc]
  simp [SyntaxPolynomial.parameterComparison, SyntaxPolynomial.power, SyntaxPolynomial.eval,
    SyntaxPolynomial.productFunctor, SyntaxPolynomial.withParameters]

theorem parameter_quantifier : quantifierConstructor (parameterAlgebra B P) =
    constantProductComparison P V' B.a.2 ≫ (K).map (quantifierConstructor B) := by
  simp only [quantifierConstructor, formula_structure, coprod.inr_desc]
  simp [SyntaxPolynomial.parameterComparison, SyntaxPolynomial.power, SyntaxPolynomial.eval,
    SyntaxPolynomial.productFunctor, SyntaxPolynomial.withParameters]

theorem parameter_atom : atomConstructor (parameterAlgebra B P) =
    (K).map (atomConstructor B) := by
  change prod.lift (𝟙 (constantFamily P X)) (terminal.from (constantFamily P X)) ≫
    coprod.inr ≫ coprod.inl ≫ coprod.inl ≫ coprod.inl ≫ (parameterAlgebra B P).str.2 = _
  rw [formula_structure]
  simp only [coprod.inl_desc, coprod.inr_desc]
  apply constantFamily_hom_ext
  simp [atomConstructor, constantFamilyFunctor, constantFamily, SyntaxPolynomial.parameterComparison,
    SyntaxPolynomial.constructors, SyntaxPolynomial.power, SyntaxPolynomial.withParameters,
    SyntaxPolynomial.eval, SyntaxPolynomial.productFunctor, constantProductComparison,
    constantUnitComparison, Category.assoc, prod.comp_lift_assoc, prod.lift_map_assoc]

end Constructors

theorem rawOver :
    raw (tagsOver P A) (parameterAlgebra S.algebra P) =
      (raw (baseTags A) S.algebra).withParameters P := by
  have hn : (raw (tagsOver P A) (parameterAlgebra S.algebra P)).nil =
      ((raw (baseTags A) S.algebra).withParameters P).nil := by
    rw [nil_over]
    simp [raw, baseTags, tagsOver_left_assoc, parameter_atom,
      ← Functor.map_comp]
  have hc : (raw (tagsOver P A) (parameterAlgebra S.algebra P)).cons =
      ((raw (baseTags A) S.algebra).withParameters P).cons := by
    rw [cons_over]
    simp only [raw, baseTags, Iso.refl_inv, Category.id_comp, tagsOver_right_assoc,
      parameter_atom, parameter_implication,
      ← Functor.map_comp]
    have h := constantProductComparison_natural (P := P)
      (coprod.inr ≫ atomConstructor S.algebra) (𝟙 S.algebra.a.2)
    rw [CategoryTheory.Functor.map_id] at h
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (K).map (implicationConstructor S.algebra)) h).trans
      (by simp [Functor.map_comp, Category.assoc, implicationConstructor]))
  exact congrArg₂ (fun n c => ListAlgebra.mk (constantFamily P S.algebra.a.2) n c) hn hc

@[reassoc] theorem map_empty (T : ListAlgebra A) {X : D} {Q : Over P}
    (g : Q ⟶ (K).obj X) :
    g ≫ (K).map (emptyValue T.asAlgebra X) =
      emptyValue (T.withParameters P).asAlgebra Q := by
  simp only [emptyValue, nil_asAlgebra, nil_over, Functor.map_comp]
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  apply constantFamily_hom_ext
  exact terminalIsTerminal.hom_ext _ _

theorem map_value (T : ListAlgebra A) :
    (sumIso P A T.carrier).hom ≫ (K).map (value T.asAlgebra) =
      value (T.withParameters P).asAlgebra := by
  apply coprod.hom_ext
  · rw [sum_left_assoc, ← Functor.map_comp]
    simp only [value, coprod.inl_desc]
    exact (Category.id_comp _).symm.trans (map_empty P T (𝟙 (constantFamily P A)))
  · rw [sum_right_assoc, ← Functor.map_comp]
    simp only [value, coprod.inr_desc]
    exact (K).map_id T.carrier

theorem map_step (T : ListAlgebra A) :
    prod.map (sumIso P A T.carrier).hom (𝟙 _) ≫
      constantProductComparison P (A ⨿ T.carrier) T.carrier ≫ (K).map (step T.asAlgebra) =
        step (T.withParameters P).asAlgebra := by
  apply case_ext
  · erw [prod.map_map_assoc, sum_left, Category.id_comp, step_left (T.withParameters P).asAlgebra, cons_asAlgebra, cons_over]
    have h := constantProductComparison_natural (P := P)
      (coprod.inl : A ⟶ A ⨿ T.carrier) (𝟙 T.carrier)
    erw [CategoryTheory.Functor.map_id] at h
    erw [← Category.assoc, h, Category.assoc, ← Functor.map_comp, step_left T.asAlgebra, cons_asAlgebra]
  · erw [prod.map_map_assoc, sum_right, Category.id_comp, step_right (T.withParameters P).asAlgebra]
    have h := constantProductComparison_natural (P := P)
      (coprod.inr : T.carrier ⟶ A ⨿ T.carrier) (𝟙 T.carrier)
    erw [CategoryTheory.Functor.map_id] at h
    erw [← Category.assoc, h, Category.assoc, ← Functor.map_comp, step_right T.asAlgebra, map_empty P T]
    rfl

theorem map_imply (T : ListAlgebra A) :
    prod.map (sumIso P A T.carrier).hom (sumIso P A T.carrier).hom ≫
      constantProductComparison P (A ⨿ T.carrier) (A ⨿ T.carrier) ≫ (K).map (imply T.asAlgebra) =
        imply (T.withParameters P).asAlgebra ≫ (sumIso P A T.carrier).hom := by
  simp only [imply, Functor.map_comp, Category.assoc]
  erw [sum_right P A T.carrier]
  have h := constantProductComparison_natural (P := P) (𝟙 (A ⨿ T.carrier)) (value T.asAlgebra)
  erw [CategoryTheory.Functor.map_id] at h
  erw [← Category.assoc (constantProductComparison _ _ _), ← h, Category.assoc,
    prod.map_map_assoc, Category.comp_id, map_value]
  erw [← map_step P T]
  simp only [Category.assoc, prod.map_map_assoc, Category.id_comp]
  erw [Category.comp_id (value (T.withParameters P).asAlgebra)]
  rfl

theorem map_atom (T : ListAlgebra A) :
    (K).map (atom (baseTags A) T.asAlgebra) =
      atom (tagsOver P A) (T.withParameters P).asAlgebra ≫ (sumIso P A T.carrier).hom := by
  apply (cancel_epi (sumIso P (⊤_ D) A).hom).mp
  apply coprod.hom_ext
  · rw [sum_left_assoc, ← Functor.map_comp]
    simp only [atom, baseTags, Iso.refl_hom, Category.id_comp, coprod.inl_desc,
      nil_asAlgebra, Functor.map_comp, Category.assoc, sum_left_assoc, map_left_tags_assoc,
      coprod.inl_desc_assoc, nil_over, Iso.inv_hom_id_assoc]
    exact congrArg ((K).map T.nil ≫ ·) (sum_right P A T.carrier).symm
  · rw [sum_right_assoc, ← Functor.map_comp]
    simp only [atom, baseTags, Iso.refl_hom, Category.id_comp, coprod.inr_desc,
      Category.assoc, sum_right_assoc, map_right_tags_assoc, coprod.inr_desc_assoc]
    exact (sum_left P A T.carrier).symm


theorem mapped_default (T : ListAlgebra A) {X : D} {Q : Over P} (f : Q ⟶ (K).obj X) :
    f ≫ (K).map (emptyValue T.asAlgebra X ≫ (coprod.inr : T.carrier ⟶ A ⨿ T.carrier)) ≫
      (sumIso P A T.carrier).inv = emptyValue (T.withParameters P).asAlgebra Q ≫ coprod.inr := by
  apply (cancel_mono (sumIso P A T.carrier).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Functor.map_comp,
    map_empty_assoc]
  exact congrArg (emptyValue (T.withParameters P).asAlgebra Q ≫ ·) (sum_right P A T.carrier).symm

abbrev baseFold (T : ListAlgebra A) := tagged (baseTags A) S.algebra S.initial T.asAlgebra

theorem read_equality (T : ListAlgebra A) :
    (equalityConstructor S.algebra) ≫ baseFold S T = emptyValue T.asAlgebra _ ≫ coprod.inr := by
  have h := hom_equality (S.initial.to (interpretation (baseTags A) T.asAlgebra))
  rw [interp_equality, comp_empty_assoc] at h
  exact h

theorem read_negation (T : ListAlgebra A) :
    (negationConstructor S.algebra) ≫ baseFold S T = emptyValue T.asAlgebra _ ≫ coprod.inr := by
  have h := hom_negation (S.initial.to (interpretation (baseTags A) T.asAlgebra))
  rw [interp_negation, comp_empty_assoc] at h
  exact h

theorem read_quantifier (T : ListAlgebra A) :
    (quantifierConstructor S.algebra) ≫ baseFold S T = emptyValue T.asAlgebra _ ≫ coprod.inr := by
  have h := hom_quantifier (S.initial.to (interpretation (baseTags A) T.asAlgebra))
  rw [interp_quantifier, comp_empty_assoc] at h
  exact h

theorem read_atom (T : ListAlgebra A) :
    (atomConstructor S.algebra) ≫ baseFold S T = atom (baseTags A) T.asAlgebra :=
  atom_tagged _ _ _ _

theorem read_implication (T : ListAlgebra A) :
    (implicationConstructor S.algebra) ≫ baseFold S T =
      prod.map (baseFold S T) (baseFold S T) ≫ imply T.asAlgebra :=
  implication_tagged _ _ _ _

abbrev familyFold (T : ListAlgebra A) :=
  (K).map (baseFold S T) ≫ (sumIso P A T.carrier).inv

def familyFoldHom (T : ListAlgebra A) :
    parameterAlgebra S.algebra P ⟶
    interpretation (tagsOver P A) (T.withParameters P).asAlgebra :=
  homOfConstructorsOfInitial (constantInitial P)
    (terminal.from _, familyFold S P T)
    (terminalIsTerminal.hom_ext _ _)
    (by
      rw [parameter_equality, interp_equality]
      change (_ ≫ (K).map (equalityConstructor S.algebra)) ≫ (K).map (baseFold S T) ≫ _ = _
      rw [Category.assoc, ← Functor.map_comp_assoc, read_equality, comp_empty_assoc]
      exact mapped_default P T (constantProductComparison P S.algebra.a.1 S.algebra.a.1))
    (by
      rw [parameter_atom, interp_atom]
      change (K).map _ ≫ (K).map (baseFold S T) ≫ _ = _
      rw [← Functor.map_comp_assoc, read_atom, map_atom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id])
    (by
      rw [parameter_negation, interp_negation]
      change (K).map _ ≫ (K).map (baseFold S T) ≫ _ = _
      rw [← Functor.map_comp_assoc, read_negation, comp_empty_assoc]
      exact (Category.id_comp _).symm.trans (mapped_default P T (𝟙 ((K).obj S.algebra.a.2))))
    (by
      rw [parameter_implication, interp_implication]
      apply (cancel_mono (sumIso P A T.carrier).hom).mp
      simp only [familyFold, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [← Functor.map_comp, read_implication, Functor.map_comp,
        ← Category.assoc (constantProductComparison _ _ _),
        ← constantProductComparison_natural, Category.assoc, ← map_imply P T]
      simp only [prod.map_map_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rfl)
    (by
      rw [parameter_quantifier, interp_quantifier]
      change (_ ≫ (K).map (quantifierConstructor S.algebra)) ≫ (K).map (baseFold S T) ≫ _ = _
      rw [Category.assoc, ← Functor.map_comp_assoc, read_quantifier, comp_empty_assoc]
      exact mapped_default P T (constantProductComparison P V S.algebra.a.2))

theorem family_evaluate (T : ListAlgebra A) :
    (evaluate (tagsOver P A) (parameterAlgebra S.algebra P) (S.stable P)
      (T.withParameters P).asAlgebra).f =
      (K).map (evaluate (baseTags A) S.algebra S.initial T.asAlgebra).f := by
  have h := congrArg (fun k => k.f.2) ((S.stable P).hom_ext
    ((S.stable P).to (interpretation (tagsOver P A) (T.withParameters P).asAlgebra))
    (familyFoldHom S P T))
  change tagged (tagsOver P A) (parameterAlgebra S.algebra P) (S.stable P)
    (T.withParameters P).asAlgebra = familyFold S P T at h
  change tagged (tagsOver P A) (parameterAlgebra S.algebra P) (S.stable P)
    (T.withParameters P).asAlgebra ≫ value (T.withParameters P).asAlgebra =
    (K).map (baseFold S T ≫ value T.asAlgebra)
  rw [h, Functor.map_comp, ← map_value P T, familyFold, Category.assoc, Iso.inv_hom_id_assoc]

theorem algebra_eqToHom {C : Type*} [Category* C] {F : C ⥤ C}
    {X Y : Endofunctor.Algebra F} (h : X = Y) :
    (eqToHom h).f = eqToHom (congrArg Endofunctor.Algebra.a h) := by subst Y; rfl

/-- Evaluating parameterized formulas in an arbitrary list algebra over the parameter. -/
def evaluationOver : Evaluation ((raw (baseTags A) S.algebra).withParameters P).asAlgebra where
  toAlgebra B :=
    eqToHom (congrArg ListAlgebra.asAlgebra (rawOver S P)).symm ≫
      evaluate (tagsOver P A) (parameterAlgebra S.algebra P) (S.stable P) B
  natural {B C} f := by
    rw [Category.assoc]
    congr 1
    exact (evaluation (tagsOver P A) (parameterAlgebra S.algebra P)
      (S.stable P) (constantInitial P)).natural f

theorem evaluate_normalization :
    ((evaluationOver S P).toAlgebra ((raw (baseTags A) S.algebra).withParameters P).asAlgebra).f =
      (K).map ((wordEvaluation S).toAlgebra (raw (baseTags A) S.algebra).asAlgebra).f := by
  dsimp only [evaluationOver, Endofunctor.Algebra.comp_f]
  rw [algebra_eqToHom]
  change 𝟙 _ ≫ _ = _
  rw [Category.id_comp]
  exact family_evaluate S P (raw (baseTags A) S.algebra)

def isInitialOver : IsInitial ((algebra S).withParameters P).asAlgebra :=
  (evaluationOver S P).initialOfSplit
    (homOver P (wordEvaluation S).inclusionHom) (homOver P (wordEvaluation S).retractHom)
    (by
      apply Endofunctor.Algebra.ext
      change (K).map (wordEvaluation S).inclusion ≫ (K).map (wordEvaluation S).retract = 𝟙 _
      rw [← Functor.map_comp, Evaluation.inclusion_retract, CategoryTheory.Functor.map_id])
    (by
      apply Endofunctor.Algebra.ext
      change (K).map (wordEvaluation S).retract ≫ (K).map (wordEvaluation S).inclusion = _
      rw [← Functor.map_comp, Evaluation.retract_inclusion, evaluate_normalization])

/-- Appendix A.1. The syntax with atoms `1 + A` supplies lists on `A` in every parameter slice. -/
def stable : StableListAlgebra A := ⟨algebra S, isInitial S, isInitialOver S⟩

end Parameters
end CategoricalEssentialIncompleteness.V46.ListsFromSyntax

namespace CategoricalEssentialIncompleteness.V46.NullaryPresentations

variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D] {V : D}

/-- The lists used for finite supports in Proposition 4.9, for each object of letters. -/
def lists (F : NullaryPresentations V) (A : D) : StableListAlgebra A :=
  let S := F.syntaxData ((⊤_ D) ⨿ A)
  ListsFromSyntax.stable (V := V) ⟨S.algebra, S.initial, S.stable⟩

end CategoricalEssentialIncompleteness.V46.NullaryPresentations
