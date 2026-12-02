/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46UltrapowerRepresentatives

/-! # Applications of representatives in the ultrapower soundness factorization -/

@[expose] public section

universe w v u
open CategoryTheory Filter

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

variable {I : Type} (U : Ultrafilter I)
local notation "η" => ArithmeticUltrapower.canonicalComparison U

local notation "M" => PredicateInterpretation.canonicalDomainFunctor 𝗣𝗔 (ArithmeticUltrapower.Model U)

variable {A : PredicateCategory 𝗣𝗔} (axioms : Hom 𝗣𝗔 A
  (CategoricalSyntax.sentenceObject
    (plainCategoricalSyntax 𝗣𝗔 (variableCarrier : PredicateCategory 𝗣𝗔) σ π d)))
local notation "proofObject" => FirstOrderModelSoundness.sentenceProofObject 𝗣𝗔
  (V := (variableCarrier : PredicateCategory 𝗣𝗔)) (σ := σ) (π := π) (d := d) (S) (A := A) axioms

local notation "c" => FirstOrderModelSoundness.sentenceConclusion 𝗣𝗔
  (V := (variableCarrier : PredicateCategory 𝗣𝗔)) (σ := σ) (π := π) (d := d) (S) (A := A) axioms

example
    (haxioms : FirstOrderModelSoundness.AxiomsProperty 𝗣𝗔
      (V := (variableCarrier : PredicateCategory 𝗣𝗔)) (σ := σ) (π := π) (d := d)
      (S) (A := A) axioms ℕ (Valid σ π d functions relations))
    (p : I → (N).obj ((E).obj proofObject)) :
    Ultrapower.transportSoundness U (η)
        (canonicalSoundnessFactor σ π d functions relations (A := A) axioms haxioms)
        ((η).hom.app ((E).obj proofObject) (Germ.ofFun p)) =
      Germ.ofFun (fun i => canonicalSoundnessFactor σ π d functions relations
        (A := A) axioms haxioms (p i)) :=
  sentence_soundness_representative (σ := σ) (π := π) (d := d) (functions := functions) (relations := relations)
    (U := U) (axioms := axioms) (haxioms := haxioms) (p := p)

end CategoricalEssentialIncompleteness.V46.NamedPlainSemantics

open CategoricalEssentialIncompleteness.V46
#print axioms Ultrapower.range_map_representative
#print axioms Ultrapower.exists_comparison_representative
#print axioms Ultrapower.model_range_representative
#print axioms Ultrapower.validity_range_representative
#print axioms Ultrapower.validity_range_constant
#print axioms Ultrapower.soundness_representative
#print axioms NamedPlainSemantics.canonical_validity_range_iff
#print axioms NamedPlainSemantics.sentence_validity_representative
#print axioms NamedPlainSemantics.sentence_validity_constant
#print axioms NamedPlainSemantics.sentence_conclusion_range_representative
#print axioms NamedPlainSemantics.sentence_soundness_representative
