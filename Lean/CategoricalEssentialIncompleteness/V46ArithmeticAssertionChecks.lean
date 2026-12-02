/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ConservativeTranslations
public import CategoricalEssentialIncompleteness.V46JaniczakFixedSpectrum
public import CategoricalEssentialIncompleteness.V46SyntacticPartialIdentity
public import CategoricalEssentialIncompleteness.V46PrintedSubstitutionPrimitiveRecursion
public import CategoricalEssentialIncompleteness.V46DiagonalSentenceWords

/-! # Signed theories, partial identities and numerical syntax -/

@[expose] public section

section


namespace CategoricalEssentialIncompleteness.V46.ConservativeTranslation

example {F G : Type*} (source : ClosureOperator (Set F))
    (target : ClosureOperator (Set G)) (f : F → G)
    (conservative : ∀ Γ x, x ∈ source Γ ↔ f x ∈ target (f '' Γ))
    {T : Set F} (closed : source T = T) : f ⁻¹' target (f '' T) = T :=
  preimage_generated source target f conservative closed

#print axioms preimage_generated

end CategoricalEssentialIncompleteness.V46.ConservativeTranslation

end

section

open FFL FFL.FirstOrder FFL.Entailment Encodable
open Janiczak Janiczak.FOL Janiczak.NativeInput
open FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping

namespace Janiczak.FOL.FixedSpectrum

example (D : Set ℕ) :
    REPred (fun w => w ∈ encode '' theory (Signed D Dᶜ)) ↔ ComputablePred (· ∈ D) :=
  signed_axiom_words_iff_recursive D

example (D : Set ℕ) :
    REPred (· ∈ TheoremWords (theory (Signed D Dᶜ))) ↔ ComputablePred (· ∈ D) :=
  signed_theorem_words_iff_recursive D

example (D : Set ℕ) :
    REPred (· ∈ TheoremWords (completeTheory D)) ↔ ComputablePred (· ∈ D) :=
  complete_theorem_words_iff_recursive D

#print axioms recursive_of_size_queries
#print axioms signed_size_queries
#print axioms signed_axiom_words_iff_recursive
#print axioms completeTheory_proves_iff_valid
#print axioms complete_theorem_words_iff_recursive
#print axioms theorem_words_enumerable
#print axioms signed_theorem_words_iff_recursive

end Janiczak.FOL.FixedSpectrum

end

section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ConcreteEvaluator FailureOfComposition.ProofSearch
open CategoricalEssentialIncompleteness.V46
open SyntacticPredicates

namespace CategoricalEssentialIncompleteness.V46.SyntacticPartialIdentity

example (C : Carrier) :
    Uniform 𝗣𝗔 (eventualGraph (index C)) (GraphMorphism.identityGraph C) :=
  history_uniform C

example (C : Carrier) :
    Uniform 𝗣𝗔 (KleeneComputation.programSection CertificateNumbering.graph (index C))
      (GraphMorphism.identityGraph C) ∧
    Uniform 𝗣𝗔 (KleeneComputation.programSection SequenceComputationNumbering.graph (index C))
      (GraphMorphism.identityGraph C) :=
  certificate_and_sequence_uniform C

example {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (C : Carrier) (x y : M) : (eventualGraph (index C)).val.Evalb ![x,y] ↔ C.val.Evalb ![x] ∧ y = x :=
  partial_identity_eval C x y

#print axioms index
#print axioms history_uniform
#print axioms certificate_and_sequence_uniform
#print axioms partial_identity_eval

end CategoricalEssentialIncompleteness.V46.SyntacticPartialIdentity

end

section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped Classical
open CategoricalEssentialIncompleteness.V46 CategoricalEssentialIncompleteness.V46.SyntacticPredicates
open CategoricalEssentialIncompleteness.V46.SyntacticSyntax CategoricalEssentialIncompleteness.V46.SyntacticSyntax.NatVectors
open FailureOfComposition.CodedObjectMembership
open SyntaxLabelRecords ConcreteNamedSubstitution NamedPostfixEncoding

namespace CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords

variable (σ π : ℕ → Carrier) (d : ℕ)

example : Primrec (occurrences σ π d) :=
  printed_occurrences_primrec σ π d

example :
    Primrec (fun p : ℕ × ℕ × ℕ => substituteTerm σ π d p.1 p.2.1 p.2.2) :=
  substituteTerm_primrec σ π d

example :
    Primrec (fun p : ℕ × ℕ × ℕ => substituteFormula σ π d p.1 p.2.1 p.2.2) :=
  substituteFormula_primrec σ π d

example (V : Carrier) (z : ℕ) :
    occurrences σ π d z =
      ExponentialLists.encode (freeVariables V σ π d (toPolynomialWord d z)) :=
  occurrences_coordinate σ π d V z

example (V : Carrier) (x t z : ℕ) :
    substituteTerm σ π d x t z =
      fromPolynomialWord d (substitutionResult V σ π d x (toPolynomialWord d t) (toPolynomialWord d z)) :=
  substituteTerm_coordinate σ π d V x t z

example (V : Carrier) (x t z : ℕ) :
    substituteFormula σ π d x t z =
      if PrintedSubstitutionTag.Parses variableCarrier σ π d false t ∧
          PrintedSubstitutionTag.Parses variableCarrier σ π d true z then
        writeOption d (substitutionResult V σ π d x (toPolynomialWord d t) (toPolynomialWord d z))
      else 0 :=
  substituteFormula_coordinate σ π d V x t z

#print axioms printed_occurrences_primrec
#print axioms writeOption_primrec
#print axioms substituteTerm_primrec
#print axioms substituteFormula_primrec
#print axioms occurrences_coordinate
#print axioms substituteTerm_coordinate
#print axioms substituteFormula_coordinate

end CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords

end

section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FailureOfComposition
open CategoricalEssentialIncompleteness.V46
open NamedArithmeticSignature NamedArithmeticFixedSubstitution

namespace CategoricalEssentialIncompleteness.V46.DiagonalSentenceWords

example {K : Type} (φ : NamedArithmeticSignature.Formula)
    (functions : ∀ n : Fin (bound+1), FunctionSymbols n.val → (Fin n.val → K) → K)
    (relations : ∀ n : Fin (bound+1), RelationSymbols n.val → (Fin n.val → K) → Prop) (ρ : ℕ → K) :
    (doubleNegation φ).Holds functions relations ρ ↔ φ.Holds functions relations ρ :=
  holds_doubleNegation φ functions relations ρ

example (φ : NamedArithmeticSignature.Formula)
    (hφ : ∀ y, y ∈ φ.freeVariables → y = 0) (n : ℕ) :
    value φ n ≠ value (doubleNegation φ) n :=
  substitution_ne_doubleNegation φ hφ n

example (e : ℕ) :
    ((PredicateInterpretation.canonicalDomainFunctor 𝗣𝗔 ℕ).map CertificateIndependentSentences.sentenceMorphism
      (NamedArithmeticLiteralTotal.omegaPoint 𝗣𝗔 ℕ e)).val.val ≠
      value (doubleNegation CertificateIndependentSentences.namedAlpha)
        (CertificateParameters.specialize CertificateIndependentSentences.searchIndex e) :=
  certificate_sentence_ne_doubleNegation e

#print axioms doubleNegation
#print axioms holds_doubleNegation
#print axioms formulaCode_ne_doubleNegation
#print axioms substitution_ne_doubleNegation
#print axioms certificate_sentence_ne_doubleNegation

end CategoricalEssentialIncompleteness.V46.DiagonalSentenceWords

end
