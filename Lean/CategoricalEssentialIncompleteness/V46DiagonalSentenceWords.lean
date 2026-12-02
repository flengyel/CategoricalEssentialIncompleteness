/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46CertificateIndependentSentences
public import CategoricalEssentialIncompleteness.V46NamedArithmeticFixedStandard

/-! # Numeral substitution and the words of diagonal sentences

Theorem 8.6 specifies the word for a numeral instance of a formula. For every
unary arithmetic formula, double negation preserves truth in each classical
structure and changes the word for each numeral instance. This applies to
the diagonal sentence in the bounded-certificate presentation.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FailureOfComposition
open CategoricalEssentialIncompleteness.V46
open NamedArithmeticSignature NamedArithmeticFixedSubstitution

namespace CategoricalEssentialIncompleteness.V46.DiagonalSentenceWords

def doubleNegation (φ : NamedArithmeticSignature.Formula) : NamedArithmeticSignature.Formula :=
  .neg (.neg φ)

theorem holds_doubleNegation {K : Type} (φ : NamedArithmeticSignature.Formula)
    (functions : ∀ n : Fin (bound+1), FunctionSymbols n.val → (Fin n.val → K) → K)
    (relations : ∀ n : Fin (bound+1), RelationSymbols n.val → (Fin n.val → K) → Prop) (ρ : ℕ → K) :
    (doubleNegation φ).Holds functions relations ρ ↔ φ.Holds functions relations ρ := by
  classical
  exact not_not

/-- The number of logical connectives and quantifiers in a formula. -/
private def connectiveSize : NamedArithmeticSignature.Formula → ℕ
  | .equal _ _ | .relation _ _ _ => 0
  | .neg φ | .all _ φ => connectiveSize φ + 1
  | .imp φ ψ => connectiveSize φ + connectiveSize ψ + 1

theorem formulaCode_ne_doubleNegation (φ : NamedArithmeticSignature.Formula) : formulaCode φ ≠ formulaCode (doubleNegation φ) := by
  intro h
  have hc := congrArg connectiveSize (NamedPostfixEncoding.formulaCode_injective h)
  change connectiveSize φ = connectiveSize φ + 1 + 1 at hc
  omega

theorem substitution_ne_doubleNegation (φ : NamedArithmeticSignature.Formula)
    (hφ : ∀ y, y ∈ φ.freeVariables → y = 0) (n : ℕ) :
    value φ n ≠ value (doubleNegation φ) n := by
  obtain ⟨out,hsub,hword,_⟩ := standard_literal_result φ hφ n
  have hneg : ∀ y, y ∈ (doubleNegation φ).freeVariables → y = 0 := hφ
  obtain ⟨out',hsub',hword',_⟩ := standard_literal_result (doubleNegation φ) hneg n
  have target : out' = doubleNegation out := by
    have hs : (doubleNegation φ).substitute 0 (NamedArithmeticSignature.numeral n) = some (doubleNegation out) := by
      simp [doubleNegation,NamedFiniteSyntax.Formula.substitute,hsub]
    exact Option.some.inj (hsub'.symm.trans hs)
  rw [hword,hword',target]
  exact formulaCode_ne_doubleNegation out

theorem certificate_sentence_ne_doubleNegation (e : ℕ) :
    ((PredicateInterpretation.canonicalDomainFunctor 𝗣𝗔 ℕ).map CertificateIndependentSentences.sentenceMorphism
      (NamedArithmeticLiteralTotal.omegaPoint 𝗣𝗔 ℕ e)).val.val ≠
      value (doubleNegation CertificateIndependentSentences.namedAlpha)
        (CertificateParameters.specialize CertificateIndependentSentences.searchIndex e) := by
  rw [CertificateIndependentSentences.sentence_value]
  exact substitution_ne_doubleNegation _ CertificateIndependentSentences.namedAlpha_freeVariables _

end CategoricalEssentialIncompleteness.V46.DiagonalSentenceWords
