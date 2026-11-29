# CEI v111 — Independent first editorial reading

Proposition D.3 is correct under consistency of PA alone. The sentence in §1.4 states exactly the result proved. No amendment is required.

## Reconstruction

Use the ordinary primitive-recursive PA proof checker and existentially quantify a proof of the falsity constant ⊥ in the external proof calculus. This gives a Σ₁ sentence G. In the standard integers a witness would be an actual finite proof, excluded by consistency. The second incompleteness theorem for the associated ordinary PA provability predicate gives PA ⊬ ¬G. The deduction theorem gives consistency of PA+G. An arithmetic structure satisfying the extension necessarily has a nonstandard proof witness. Appendix D only requires a countable model transported to a carrier with underlying set ℕ. This does not assert that the ordinary arithmetic structure satisfies the extension.

Diagonal evaluation is single-valued provably in PA. Its even and odd outputs therefore define disjoint Σ₁ predicates α and β. Conjoining each with G preserves complexity and provable disjointness and empties both standard domains. Searching for a witness and returning the input realizes the corresponding partial identity, with the graph equivalence provable in PA. In PA+G both guarded predicates are provably equivalent to their unguarded forms. The quotient keeps program codes and takes PA-provable graph equivalence to equivalence in the extension. D.2 applies because the even/odd coproduct isomorphism is already in S_PA, and the quotient of the PA Turing morphism is Turing for the consistent extension. The extension need not be arithmetically sound.

For a putative PA separator, its two order inequalities, its complementary domains' meet-zero equation and their join-top equation all transfer to PA+G. In formula presentations these say implication, inconsistency of conjunction and exhaustive disjunction, universally in the input. The transferred separator contradicts D.2. No reflection of joins or complements is required. The proposition disproves a converse based solely on the standard domains. It supplies no general criterion for deciding which disjoint pairs represent separable idempotents.

## Primary citation

Gödel, *Über formal unentscheidbare Sätze der Principia Mathematica und verwandter Systeme I*, Monatshefte für Mathematik und Physik 38 (1931), 173–198, printed p. 196, Satz XI. The original statement assumes a recursive, consistent class of formulas over Gödel's system and explicitly singles out P. It uses ordinary consistency. The manuscript invokes the modern PA instance with its usual proof predicate. The original passage does not literally name present-day first-order PA. [Primary facsimile, printed page 196](https://www.w-k-essler.de/pdfs/goedel.pdf). [Publisher](https://doi.org/10.1007/BF01700692).

## Earlier repairs

Proposition 4.9 and Appendix A.7 obtain lists of the actual positive and negative axiom labels by recursion on derivations. Recognition of lists uses the syntax for atoms 1+A, available for every A, including in parameter slices. The finite subsequence test filters the occurrence/support list by a candidate valuation, including repeated occurrences. Concatenation of both positive supports gives a single valuation for both derivations, and disjointness ensures both negative supports are missed. Stable regular images bring a pair of derivations to a common cover. Decision of equality on X suffices without decision of membership in either signed subobject.

Lemma 6.8 works after transporting arbitrary rule-label and conclusion objects to predicate presentations. The distinct arity tags, empty tuple code zero, singleton identity coding and one-plus-pair node code ensure that all children precede their parent in induction, including at unary nodes. Coded witness lists give finite conjunctions of Σ₁ tests. Determinacy compares children-first value lists in PA, while totality on valid trees uses the chosen algebra's totality in T. The zero-arity case has no child argument and requires the premise tuple to have code zero.

In §8.9 the typed coproduct isomorphism sends 2m to the first injection at m and 2m+1 to the second. Its numerical graph is identity after coding the coproduct, consistent with §8.1. A recursive separator in Rec would give complementary c.e. partial identities, contrary to the diagonal theorem.

## Coverage and seal

The recursive manuscript input tree through all ten numbered sections and Appendices A–E was surveyed. Detailed mathematical reconstruction covered §1.4, D.1–D.3 and the cited syntactic and model interpretation machinery, together with the three earlier repairs above. This is an editorial review with focused proof checking, not independent rederivation of every theorem or verification of Lean. No other referee report, correspondence, or Lean development was used in the reconstruction. The released PDF renders D.3 and its citation as inspected. Both hashes were computed from the release files.

PDF SHA-256: d9f80fba30577f670cc01729a7d78813fe37a5460febd0458e506adcd12bb04a

Source ZIP SHA-256: 014fadc7477a057898dd1b373f5b84d9b4ef6bbe338f88917cd702ad46ae415b

Reviewer: OpenAI Codex (GPT-6), independent first editorial reading.
Filed UTC: 2026-11-29T05:58:01Z
