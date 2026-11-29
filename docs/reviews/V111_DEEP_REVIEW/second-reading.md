# Independent second editorial reading of v111

No newly necessary manuscript correction was found in this reading.

Model assigned for this reading — gpt-6.1-sol.

Completed UTC — 2026-11-29T06:03:30Z.

## Exact scope and independence

The reading used the exact publication PDF and source ZIP in `build/v111-deep-edits/manuscript`. The PDF contains 112 pages. The recursive TeX input closure from the ZIP contains 26 files, all present. I read the abstract, Preface, Sections 1–10, Appendices A–E and references, tracing the dependencies of the new counterexample and the finite-support consistency assertions. Close checks covered Section 1.4, Proposition D.3 on pages 105–106, Proposition 4.9 on pages 25–26, Appendix A.7 on pages 93–94, Lemma 6.8 on pages 41–43 and Lemma 8.9 on pages 65–66.

The mathematical reconstruction preceded consultation of external historical sources. No other editorial reports, correspondence or Lean source were consulted. Appendix E was read as publication text after reconstructing the mathematics. This report records an independent editorial and mathematical reading. It does not certify a fresh Lean build. A fresh source-to-PDF build was completed independently from the exact ZIP as recorded below.

The manuscript and publication artifacts were left unchanged.

## Reconstruction of the empty-domain counterexample

Let G be the usual Sigma-1 sentence Prov_PA(bottom), using the ordinary arithmetized proof predicate for PA. Under the hypothesis that PA is consistent, the standard model satisfies not G. Gödel's second incompleteness theorem gives PA does not prove not G. The deduction theorem therefore makes PA + G consistent.

The predicates alpha and beta from Section 8.1 are Sigma-1 and PA proves their universal disjointness. They describe even and odd outputs of the diagonal computation. Define C0(x) = G and alpha(x), and C1(x) = G and beta(x). Conjunction preserves Sigma-1 complexity. Witness search for either predicate, returning x on success, supplies a partial identity of the required type omega ⇀ omega. PA proves that C0 and C1 are disjoint. Their standard truth sets are both empty because G is false in the standard model.

A hypothetical syntactic separator consists of two Sigma-1 restriction idempotents c and c' with PA-provable disjointness and coverage and with PA-provable inclusions of C0 into c and C1 into c'. Applying the quotient from S_PA to S_(PA+G) preserves order, meets, joins, zero and identity, hence complementarity. Since PA+G proves G, the guarded predicates become alpha and beta in that quotient. The hypothetical separator would therefore separate the diagonal pair in S_(PA+G), contradicting Corollary D.2.

The required semantic witness is a model M of PA+G. Completeness supplies one because that theory is consistent. Such a model must be nonstandard, since the standard model satisfies not G. A countable model can be transported to the underlying set N as in Appendix D. The transported arithmetic operations and relations retain the nonstandard structure. Having carrier N does not impose the standard interpretation of arithmetic.

In M, G has an internal proof-code witness. That witness is nonstandard, because PA has no actual finite proof of bottom under the consistency hypothesis. Interpretation of the program graphs quantifies over the whole model, including its nonstandard traces. Proposition 7.1, Lemma 7.2 and Corollary 7.3 apply to this M without an assumption of standardness or Sigma-1 soundness. Corollary D.2 uses precisely that generality. The source conditionals are available for syntactically complementary pairs, and the interpreted identity on omega is nonzero because the model is nonempty.

The standard pair of sets is recursively separable. The syntactic pair of restriction idempotents is inseparable. This difference follows from the universal PA-provability conditions defining syntactic order and complementarity. A standard separator alone supplies no such universal PA proof. The quotient argument rules out all syntactic complementary separators, including separators represented by nontrivial Sigma-1 predicates.

## Limits and consistency of the claims

Section 1.4 states an existential counterexample under consistency of PA and then asks for a characterization of the pairs for which standard separability implies syntactic separability. Proposition D.3 supports that formulation. It gives no characterization, no assertion that every empty standard pair is syntactically inseparable, and no claim that a range functor preserves inseparability.

Appendix D explicitly observes that its target restriction lattices are Boolean and that images of disjoint pairs have separators. Its diagonal argument also correctly distinguishes a Turing morphism in the source from its image in the product of partial-function categories. Appendix C supplies the independent failure-of-lifting example. These passages are compatible with the new counterexample and with the lift hypothesis in Theorem 3.1.

The arithmetic incompleteness theorem in Section 8.1 restricts the stated semantic incompleteness conclusion to the standard interpretation and ultrapowers of the standard model. Its use of a model K of the axiom set to interpret decoded sentences is distinguished from the model interpreting syntax codes. The unrestricted model argument used for diagonal inseparability in Corollary 7.3 remains separate in the mathematical hypotheses.

The final subsection D.3 concerns Th(N), whose completeness supplies the full graph-equivalence quotient. The claimed isomorphism with Rec follows because equality of the two standard partial recursive graphs is an arithmetic sentence true in N exactly when it belongs to Th(N). The earlier restriction to c.e. T in the numeral-observation subsection is local. The statement about Th(N) is compatible with its non-c.e. axiom set.

## Finite-support and derivation checks

Proposition 4.9 retains the extra hypothesis that the atom object X has decidable equality. Theorem 4.7 supplies the stable syntax and derivation hypotheses used by Appendix A.7. The list construction in A.7 uses syntax on 1+A, recognizes valid list encodings, and obtains parameter-stable list initiality. It does not require decidable equality on the support sources a and b.

The Boolean test defining Q ranges over a finite list of subsequences. Filtering the joint occurrence-and-support list against an arbitrary test list gives a subsequence with the same membership values on every relevant atom. This provides the asserted universal property under change of parameters. Signed leaves, logical axioms, generalization and modus ponens preserve that property. The initial derivation algebra therefore assigns supports to arbitrary families of derivations.

For two derivations of opposite conclusions, the union of their positive supports gives one valuation for both. Disjointness excludes the negative supports. The opposite Boolean values force the common parameter object to be initial. Pulling back the two regular-epimorphic conclusion covers over the theorem/refutation intersection then proves that intersection zero. This last cover step is what makes the conclusion internal, including generalized elements.

Lemma 6.8 builds finite ordered trees with strictly smaller child codes, Sigma-1 validity predicates and deterministic conclusion computations. The nullary case uses the code 0 for the empty tuple. The evaluation relation is Sigma-1, and PA-provable functionality follows by comparing node values in children-before-parent order. Totality and preservation of the slice conclusion use induction in T with the supplied algebra equations. The uniqueness argument uses universal T-provable graph equivalence, which is the equality notion of S_T. The transport from the chosen predicate presentation to the original object is correctly typed.

Lemma 8.9 explicitly uses the same finite positive-support list for both coded derivations. Its substitution and equality interpretation, quantifier erasure, logical-scheme checks and induction occur in PA. This provides internal consistency of the signed-atom theory, including internally finite derivations in nonstandard models. It proves no consistency statement for PA from PA. Essential incompleteness then follows from the inseparable diagonal pair and Corollary 4.8.

The three-point example does not apply Proposition 4.9 to V. Appendix B.10 states that V lacks decidable equality. Section 10 supplies its componentwise finite-proof consistency argument and its first-order erasure argument. The Miller example retains the common-domain and common-value requirement for programs across all binary representations, which supports the stated uniform inseparability claim.

## Print, quotations and references

Rendered inspection covered pages 7, 25, 42–43, 65–66, 93–94 and 105–106. The relevant displayed formulas, restriction arrows, subscripted theories, negations and cross-references are legible. Proposition 4.9 starts on page 25 and its proof continues on page 26. Proposition D.3 starts on page 105 and concludes on page 106. Subsection D.3 starts later on page 106. The proposition/subsection reuse of D.3 is intelligible from the explicit word “Proposition” in Section 1.4.

The guarded predicates, the consistency argument for PA+G and the quotient contradiction agree between the PDF and the exact ZIP source. The source input paths are closed under recursive inclusion. The bibliography entries and cited theorem labels were checked for internal consistency with the manuscript's uses.

The Preface's short Heller quotation was checked against the original article, printed page 1252, in `historical_source_check/Heller-ExistenceTheoremRecursion-1990.pdf`. The exact quoted wording and its page attribution agree. The publisher's extract independently agrees at https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/an-existence-theorem-for-recursion-categories/5A24053486108F86AF005D88D63D40E8 . This reading does not claim external re-verification of every bibliographic attribution in the 46-item reference list.

## Independent source-to-PDF reproduction

The first fresh build attempts exposed local runtime configuration failures. The default pdflatex invocation lacked its format and Tectonic could not retrieve an uncached bundle. After the working local TeX configuration was supplied, I extracted the exact ZIP again into the fresh directory `/tmp/guard-second-rebuild/manuscript` and ran `bash /workspace/scratch/4d3197add26d/build/runtex.sh /tmp/guard-second-rebuild`.

The build exited successfully and produced `main.pdf` with 112 pages and 1,218,888 bytes. Its SHA-256 is `f0a75dac93f0767fac3d9715bdc769a6b04602bdd2c5075f04abf07698d12822`, exactly matching the publication PDF. The final log has one underfull-box notice in the Pour-El bibliography entry. It has no overfull boxes, unresolved-reference notices or other warnings. The ZIP therefore reproduces the exact publication PDF in the supplied edition environment.

## Final artifact hashes

PDF — `logical_consequence_and_essential_incompleteness_v111.pdf`

`f0a75dac93f0767fac3d9715bdc769a6b04602bdd2c5075f04abf07698d12822`

ZIP — `logical_consequence_v111_source.zip`

`fcdc50a3ff51ef19b21255c4db8aade33421b496784c1e2173b99958faaebaab`

Both match the assigned publication hashes. Confidence in the reconstructed counterexample and the focused consistency checks is high.
