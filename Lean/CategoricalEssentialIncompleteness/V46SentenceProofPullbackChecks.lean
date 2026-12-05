/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46SentenceProofPullback
public import CategoricalEssentialIncompleteness.V46SyntacticGeneratedTheory

/-! # The two projections of the sentence proof-code pullback in Theorem 6.9 -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoricalEssentialIncompleteness.V46
open SyntacticPredicates SyntacticGeneratedTheory SyntacticSentenceImages

variable (T : ArithmeticTheory) [𝗣𝗔 ⪯ T]
variable (V : PredicateCategory T) (σ π : ℕ → PredicateCategory T) (d : ℕ)
local notation "S" => SyntacticSyntax.plainCategoricalSyntax T V σ π d
variable {A : PredicateCategory T} (axioms : A ⟶ (S).sentenceObject)
local notation "c" => conclusion T V σ π d axioms

example : CategoryTheory.Iso (C := PredicateCategory T)
    (sentenceDomain T c (S).sentenceInclusion) (sentenceProofObject T V σ π d axioms) :=
  proofPullbackIso T c (S).sentenceInclusion

example {P Fm S₀ : PredicateCategory T} (f : P ⟶ Fm) (j : S₀ ⟶ Fm) [Mono j] :
    (proofPullbackIso T f j).hom ≫ pullback.fst f j = proofInclusion T f j ∧
    (proofPullbackIso T f j).hom ≫ pullback.snd f j = proofConclusion T f j :=
  ⟨proofPullbackIso_fst T f j, proofPullbackIso_snd T f j⟩

#print axioms CategoricalEssentialIncompleteness.V46.SyntacticSentenceImages.proofPullbackIso
