/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46UltrapowerTransport
public import CategoricalEssentialIncompleteness.V46NamedPlainUltrapowerSoundness

/-! # Representatives in the ultrapower soundness factorization -/

@[expose] public section

universe w v u

open CategoryTheory Filter

namespace CategoricalEssentialIncompleteness.V46.Ultrapower

variable {I : Type u} (U : Ultrafilter I)

/-- The coordinate test for the range also covers an empty source. -/
theorem range_map_representative {X Y : Type u} (f : X → Y) (y : I → Y) :
    Germ.ofFun y ∈ Set.range (Germ.map f : Obj U X → Obj U Y) ↔
      ∀ᶠ i in (U : Filter I), y i ∈ Set.range f := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    induction x using Germ.inductionOn with | _ x =>
      have he : ∀ᶠ i in (U : Filter I), f (x i) = y i := Germ.coe_eq.mp hx
      exact he.mono fun i hi => ⟨x i, hi⟩
  · intro hy
    obtain ⟨i, x, _⟩ := hy.exists
    let choose : I → X := fun j => if h : y j ∈ Set.range f then h.choose else x
    refine ⟨Germ.ofFun choose, Germ.coe_eq.mpr ?_⟩
    filter_upwards [hy] with j hj
    change f (choose j) = y j
    simpa only [choose, dite_eq_left hj] using hj.choose_spec

variable {C : Type v} [Category.{w} C] {G H : C ⥤ Type u}
variable (η : G ⋙ functor U ≅ H)

/-- Every interpreted element admits a family of standard representatives. -/
theorem exists_comparison_representative {S : C} (s : H.obj S) :
    ∃ x : I → G.obj S, η.hom.app S (Germ.ofFun x) = s := by
  obtain ⟨g, hg⟩ := (η.app S).toEquiv.surjective s
  induction g using Germ.inductionOn with | _ g => exact ⟨g, hg⟩

/-- Coordinate test for the interpreted conclusion morphism. -/
theorem model_range_representative {P S : C} (c : P ⟶ S) (x : I → G.obj S) :
    η.hom.app S (Germ.ofFun x) ∈ Set.range (H.map c) ↔
      ∀ᶠ i in (U : Filter I), x i ∈ Set.range (G.map c) := by
  rw [← range_map_representative]
  have hn (p : Obj U (G.obj P)) :
      η.hom.app S (Germ.map (G.map c) p) = H.map c (η.hom.app P p) :=
    congrArg (fun (g : (G ⋙ functor U).obj P ⟶ H.obj S) => g p) (η.hom.naturality c)
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨q, hq⟩ := (η.app P).toEquiv.surjective p
    refine ⟨q, (η.app S).toEquiv.injective ?_⟩
    exact (hn q).trans ((congrArg (H.map c) hq).trans hp)
  · rintro ⟨q, hq⟩
    exact ⟨η.hom.app P q, (hn q).symm.trans (congrArg (η.hom.app S) hq)⟩

/-- Coordinate test for the transported validity inclusion. -/
theorem validity_range_representative {S : C} {V : Type u} (v : V ⟶ G.obj S)
    (x : I → G.obj S) :
    η.hom.app S (Germ.ofFun x) ∈ Set.range (transportValidity U η v) ↔
      ∀ᶠ i in (U : Filter I), x i ∈ Set.range v := by
  rw [← range_map_representative]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p, (η.app S).toEquiv.injective hp⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, congrArg (η.hom.app S) hp⟩

/-- A constant family is transported into validity exactly when its value is valid. -/
theorem validity_range_constant {S : C} {V : Type u} (v : V ⟶ G.obj S) (t : G.obj S) :
    η.hom.app S (Germ.ofFun fun _ : I => t) ∈ Set.range (transportValidity U η v) ↔
      t ∈ Set.range v :=
  (validity_range_representative U η v _).trans Filter.eventually_const

/-- The transported soundness factor computes on standard representatives coordinatewise. -/
theorem soundness_representative {P : C} {V : Type u} (e : G.obj P ⟶ V)
    (p : I → G.obj P) :
    transportSoundness U η e (η.hom.app P (Germ.ofFun p)) = Germ.ofFun (fun i => e (p i)) := by
  change Germ.map e ((η.app P).toEquiv.symm ((η.app P).toEquiv (Germ.ofFun p))) = _
  exact congrArg (Germ.map e) ((η.app P).toEquiv.symm_apply_apply (Germ.ofFun p))

end CategoricalEssentialIncompleteness.V46.Ultrapower

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open CategoricalEssentialIncompleteness.V46.SyntacticPredicates
open CategoricalEssentialIncompleteness.V46.SyntacticLists

namespace CategoricalEssentialIncompleteness.V46.NamedPlainSemantics
open SyntacticSyntax NamedPostfixEncoding SyntacticGeneratedTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable (σ π : ℕ → PredicateCategory 𝗣𝗔) (d : ℕ)
local notation "S" => plainCategoricalSyntax 𝗣𝗔 (variableCarrier : PredicateCategory 𝗣𝗔) σ π d
local notation "G" => F 𝗣𝗔 ℕ
local notation "E" => realization 𝗣𝗔
local notation "N" => PredicateInterpretation.canonicalDomainFunctor 𝗣𝗔 ℕ
local notation "codes" => canonicalCodeComparison
local notation "sentences" => (E).obj (S).sentenceObject
variable {K : Type w}
  (functions : ∀ n : Fin (d + 1), Symbols σ n.val → (Fin n.val → K) → K)
  (relations : ∀ n : Fin (d + 1), Symbols π n.val → (Fin n.val → K) → Prop)
local notation "vK" => canonicalValidityInclusion σ π d functions relations
local notation "truth" => Valid σ π d functions relations

/-- A standard interpreted code lies in the validity inclusion exactly when its
sentence, recovered by the code comparison, is valid in the chosen structure. -/
theorem canonical_validity_range_iff (s : (N).obj sentences) :
    s ∈ Set.range vK ↔
      truth ((G).map (S).sentenceInclusion ((codes).inv.app (S).sentenceObject s)) := by
  let k := ((codes).app (S).sentenceObject).toEquiv
  constructor
  · rintro ⟨v, rfl⟩
    change k.symm (k v.val) ∈ sentenceValiditySet σ π d functions relations
    exact (congrArg (fun u => u ∈ sentenceValiditySet σ π d functions relations)
      (k.symm_apply_apply v.val)).mpr v.property
  · intro hs
    exact ⟨⟨k.symm s, hs⟩, k.apply_symm_apply s⟩

variable {I : Type} (U : Ultrafilter I)
local notation "η" => ArithmeticUltrapower.canonicalComparison U
local notation "M" => PredicateInterpretation.canonicalDomainFunctor 𝗣𝗔 (ArithmeticUltrapower.Model U)

/-- The validity test on a family uses the explicit satisfaction of its decoded sentences in K. -/
theorem sentence_validity_representative (s : I → (N).obj sentences) :
    (η).hom.app sentences (Germ.ofFun s) ∈ Set.range (Ultrapower.transportValidity U (η) vK) ↔
      ∀ᶠ i in (U : Filter I),
        truth ((G).map (S).sentenceInclusion ((codes).inv.app (S).sentenceObject (s i))) := by
  apply (Ultrapower.validity_range_representative U (η) vK s).trans
  exact Filter.eventually_congr (Eventually.of_forall
    (fun i => canonical_validity_range_iff σ π d functions relations (s i)))

/-- The standard diagonal interprets validity of the named sentence in K. -/
theorem sentence_validity_constant (t : (N).obj sentences) :
    (η).hom.app sentences (Germ.ofFun fun _ : I => t) ∈
        Set.range (Ultrapower.transportValidity U (η) vK) ↔
      truth ((G).map (S).sentenceInclusion ((codes).inv.app (S).sentenceObject t)) :=
  (Ultrapower.validity_range_constant U (η) vK t).trans
    (canonical_validity_range_iff σ π d functions relations t)

variable {A : PredicateCategory 𝗣𝗔} (axioms : Hom 𝗣𝗔 A
  (CategoricalSyntax.sentenceObject
    (plainCategoricalSyntax 𝗣𝗔 (variableCarrier : PredicateCategory 𝗣𝗔) σ π d)))
local notation "proofObject" => FirstOrderModelSoundness.sentenceProofObject 𝗣𝗔
  (V := (variableCarrier : PredicateCategory 𝗣𝗔)) (σ := σ) (π := π) (d := d) (S) (A := A) axioms
local notation "c" => FirstOrderModelSoundness.sentenceConclusion 𝗣𝗔
  (V := (variableCarrier : PredicateCategory 𝗣𝗔)) (σ := σ) (π := π) (d := d) (S) (A := A) axioms

/-- The theorem image has its own coordinate test, using the actual sentence-conclusion morphism. -/
theorem sentence_conclusion_range_representative (s : I → (N).obj sentences) :
    (η).hom.app sentences (Germ.ofFun s) ∈ Set.range ((M).map ((E).map c)) ↔
      ∀ᶠ i in (U : Filter I), s i ∈ Set.range ((N).map ((E).map c)) :=
  Ultrapower.model_range_representative U (η) ((E).map c) s

/-- The actual soundness factor sends a family of proofs to the family of their valid conclusions. -/
theorem sentence_soundness_representative
    (haxioms : FirstOrderModelSoundness.AxiomsProperty 𝗣𝗔
      (V := (variableCarrier : PredicateCategory 𝗣𝗔)) (σ := σ) (π := π) (d := d)
      (S) (A := A) axioms ℕ (Valid σ π d functions relations))
    (p : I → (N).obj ((E).obj proofObject)) :
    Ultrapower.transportSoundness U (η)
        (canonicalSoundnessFactor σ π d functions relations (A := A) axioms haxioms)
        ((η).hom.app ((E).obj proofObject) (Germ.ofFun p)) =
      Germ.ofFun (fun i => canonicalSoundnessFactor σ π d functions relations
        (A := A) axioms haxioms (p i)) :=
  Ultrapower.soundness_representative U (η) (P := (E).obj proofObject)
    (V := (sentenceValiditySet σ π d functions relations : Type))
    (canonicalSoundnessFactor σ π d functions relations (A := A) axioms haxioms) p

end CategoricalEssentialIncompleteness.V46.NamedPlainSemantics
