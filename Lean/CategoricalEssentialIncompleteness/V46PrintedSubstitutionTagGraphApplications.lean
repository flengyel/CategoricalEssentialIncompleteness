/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46PrintedSubstitutionTagGraph

/-! # Applications of the arithmetic graph of the numerical substitution tag -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped Classical
namespace CategoricalEssentialIncompleteness.V46.PrintedSubstitutionTag

open SyntacticPredicates SyntacticSyntax SyntacticSyntax.Coding
open SyntaxLabelRecords SyntaxLabelRecords.Constructor ConcreteNamedSubstitution
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable (V : Carrier) (σ π : ℕ → Carrier) (d : ℕ)

example : 𝗣𝗔 ⊢ tagFailureSentence V σ π d :=
  tag_failure_PA (V := V) (σ := σ) (π := π) (d := d)

example : 𝗣𝗔 ⊢ tagSuccessSentence V σ π d :=
  tag_success_PA (V := V) (σ := σ) (π := π) (d := d)

end CategoricalEssentialIncompleteness.V46.PrintedSubstitutionTag

open CategoricalEssentialIncompleteness.V46.PrintedSubstitutionTag
#print axioms parseGraph_eval
#print axioms tagGraph_eval
#print axioms tag_total_PA
#print axioms tagGraph_signature
#print axioms tag_signature
#print axioms tag_failure_PA
#print axioms tag_success_PA
