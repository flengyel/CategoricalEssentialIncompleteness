# Second independent reading of CEI v111

One local notation correction is required. The reading found no further correction to the stated mathematical arguments within the scope below.

Reader identity — Codex, independent reader `/root/edition_second_reading`.

Filed UTC — 2026-11-29T05:50:00Z.

## Exact edition and independence

The manuscript is Florian Lengyel, *Logical consequence and essential incompleteness in recursion categories*, Version 111, dated 28 November 2026, 112 printed pages. The two supplied SHA-256 digests were recomputed and agree byte for byte.

| Artifact | SHA-256 |
| --- | --- |
| `build/v111-deep-edits/manuscript/logical_consequence_and_essential_incompleteness_v111.pdf` | `8cfb4e2ae4b2d3bc684c648eb60590457907fefdd05702b967493af0bf55fd81` |
| `build/v111-deep-edits/manuscript/logical_consequence_v111_source.zip` | `df3f184d8b96160f026651adf4f418b5a9f77bc33f41bf82ffad342330a85bc5` |

I reconstructed the arguments from the PDF and the ZIP's LaTeX source before viewing any peer report, disposition, correspondence, or Lean implementation. I have viewed none of those materials. Appendix E was read as part of the manuscript. The parent subsequently confirmed the one correction reported immediately and requested verification against a successor galley. That verification belongs to a subsequent filing. This report preserves the v111 result.

The source traversal followed `main.tex` through its included files and the four nested Section 8 inputs. The continuous reading covered the front matter, ten numbered sections, Appendices A–E, and references. All 112 printed pages were inspected in rendered contact sheets. Enlarged inspections covered pp. 25, 42, 71, 93–94 and 107. The rendering inspection checks the displayed document's layout and critical formula placement. It does not amount to high-resolution proofreading of every glyph.

## Finding second-reading/F1

On printed p. 65, the first paragraph of the proof of Lemma 8.9 invokes Corollary 7.3 with “the chosen” `\tau_{\PA},b`. The role in that application is the coproduct isomorphism introduced as `\zeta` in Section 8.1, p. 50. No `b` is introduced for that role in Section 8. The ZIP source confirms the literal text at `latex/sections/08-essential-incompleteness-of-arithmetic.tex`, line 386.

Replace

```latex
chosen $\tau_{\PA},b$.
```

with

```latex
chosen $\tau_{\PA},\zeta$.
```

This repairs the antecedent without changing the mathematical application. The correction was sent immediately to the coordinating reader. Its necessity follows directly from the definitions and the typed application of Corollary 7.3. The editorial principle used is the introduction and consistency of notation in Knuth–Larrabee–Roberts, Section 1, points 11 and 14, printed pp. 2–3.

## Actual outline and dependencies

| Part | Reading function and principal dependency |
| --- | --- |
| Abstract, contents, preface, pp. 1–4 | State the free-theory construction, historical definition choice and three examples. |
| 1, pp. 5–11 | 1.1 introduces signed generators and the adjunction. 1.2 explains diagonal comparison. 1.3 introduces the theorem-object slice. 1.4 previews arithmetic, Miller and cosheaf examples. 1.5.1–1.5.4 place the constructions among partial-computation, diagonal, theory and internal-arithmetic antecedents. |
| 2, pp. 11–13 | 2.1 fixes restriction, range, splitting and partial-map conventions. 2.2 supplies products, coproducts, connectedness and weak choice. 2.3 fixes the adopted recursion and Turing category definitions. |
| 3, pp. 13–16 | 3.1 proves comparison from a lifted reversed conditional. 3.2 derives source inseparability and supplies compatible joins. 3.3 reconstructs the earlier dominical diagonal argument with its own hypotheses. |
| 4, pp. 16–26 | 4.1 identifies derivation images and interpreted theory domains. 4.2 gives semantic incompleteness. 4.3 pulls separators back. 4.4 gives generation and translations. 4.5 compares deduction across ambient categories. 4.6 proves the free adjunction, the separator equivalence and finite-support consistency. |
| 5, pp. 26–30 | 5.1 establishes Turing structure in partial slices. 5.2 proves the two adjunctions on underlying partial-map categories. 5.3 transfers essential incompleteness using a point of the theorem object and evaluation of closed theories. |
| 6, pp. 30–44 | Defines the universal graph quotient and proves its coding properties. 6.1 constructs the regular predicate presentation. 6.2 proves parameterized syntax and lists. 6.3 realizes occurrence lists and admissible substitution. 6.4 constructs finite derivations and their theorem images. |
| 7, pp. 44–49 | 7.1 supplies source conditionals. 7.2 proves regular preservation under model interpretation. 7.3 proves soundness on standard codes. 7.4 transfers it to arithmetic ultrapowers by natural comparison. |
| 8, pp. 50–67 | 8.1 combines diagonal representation, proof search and semantic consistency. 8.2 constructs the parameterized derivation family. 8.3 gives one independent-sentence morphism. 8.4 identifies numerical and syntactic proof objects. 8.5–8.6 derive numerical inseparability and its functoriality. 8.7 proves signed internal consistency and applies the slice theorem. |
| 9, pp. 67–75 | 9.1 constructs representation-independent universal computation. 9.2 reduces diagonal sets to the cuts at one half. 9.3 constructs regular splitting, syntax, derivations and the ordered-field theory. 9.4 applies the theorem-object construction. |
| 10, pp. 75–85 | Constructs the diagram category and recursion subcategory. 10.1 proves internal inseparability. 10.2 distinguishes endpoint evaluation from vertex 0. 10.3 proves propositional closure and endpoint incompleteness. 10.4 proves first-order conservativity and consistency. 10.5 applies the slice theorem. |
| A, pp. 85–94 | A.1–A.3 define parameterized syntax, occurrence lists and capture-sensitive substitution. A.4–A.6 derive closure from inference initiality. A.7 constructs finite supports in the general category. |
| B, pp. 94–101 | B.1 identifies cosheaves with diagrams. B.2 proves the partial-map properties. B.3 gives the universal object and frame. B.4 proves the Turing property including domain equality. B.5 proves the splitting equivalences and separation from the numerical example. |
| C, pp. 101–104 | Gives an explicit recursion category in which a target separator's conditional has no source lift, bounding the comparison theorem. |
| D, pp. 104–106 | Constructs faithful families of model interpretations, handles theory extension and numeral instances, and identifies the quotient for the complete theory of the standard model. |
| E and references, pp. 106–112 | Restates the mathematical obligations behind the cited formal declarations. The bibliography provides 45 entries and the source links. |

The central contribution reconstructed from this order is the free theory of a signed pair together with the equivalence between inseparability and essential incompleteness when the generated theory is consistent. Diagonal comparison supplies pairs under a lifting condition. The examples then verify the syntax, image and consistency hypotheses needed for their applications. No rearrangement is recommended by this reading.

## Answers to the four prelisted questions

### 1. Miller span and splitting identities

Work in `D_a = Tot(Split(E_a))`. For a monomorphism `m : B → C`, Proposition 9.5, printed p. 72, constructs the partial inverse `m† : C ⇀ B`. Its two identities are

\[
 m^\dagger m=1_B,\qquad mm^\dagger=1_{m(B)}=\overline{m^\dagger}.
\]

For `g : B → D`, the monic span and its represented partial morphism are

\[
 C\xleftarrow{\ m\ }B\xrightarrow{\ g\ }D,
 \qquad gm^\dagger:C\rightharpoonup D.
\]

Thus the restriction idempotent is on `C`, while `m†m` is an endomorphism of `B`. The second identity is the partial identity on the image, with its ambient source `C`. The printed arrow endpoints and displayed identities agree. The symbol `D` here is an object and `D_a` the category.

### 2. Proposition 4.9 and one common valuation

Proposition 4.9, pp. 25–26, inherits Theorem 4.7. In particular, the ambient restriction category is split, its total category is regular with disjoint pullback-stable finite coproducts, and every total monomorphism has a partial inverse. The fixed variable object has decidable equality. For every atom object, the required syntax and variable-list algebras are initial in every parameter slice. Initial derivation algebras exist for every sentence-axiom subobject, including those in the target presentations used by the adjunction.

The additional hypothesis specific to Proposition 4.9 is decidable equality on the atom object `X`. Disjointness of `a,b ↪ X` is also stipulated there. Consistency is a conclusion. The point of A.7 is that list objects for arbitrary atom and support objects are derived from the inherited syntax hypotheses by encoding lists inside the syntax on `1+A`. They are not silently assumed as extra structure.

For derivations `d,e` over one parameter object, let `P_d,P_e` list their positive leaves and `N_d,N_e` their negative leaves. Use

\[
 K=i_aP_d\mathbin{++}i_aP_e,
 \qquad v_K(x)=\operatorname{mem}(x,K).
\]

The same `K` is used for both derivations. Every positive leaf is true. Disjointness of `a,b` makes every negative label absent from `K`, so every negative signed leaf is true. Equalities receive true, quantifiers retain the body's value, and connectives have their Boolean values. Admissible substitution preserves that value, validating all seven logical schemes. Both inference rules preserve it.

A.7 establishes this internally using the subobject of conclusions with supports that are true under every compatible finite-list valuation, with that condition expressed by the finite subsequences of the occurrence and support list. It then obtains supports from derivation initiality. If the two conclusions are `φ` and `¬φ`, the common valuation makes both true, forcing the parameter object to be initial. Regular epimorphic covers of the intersection of the theorem and refutation subobjects reduce that intersection to zero. This last cover argument is needed to pass from paired derivations to categorical consistency.

The valuation satisfies only the finite support constraints of these derivations. It supplies no decision on the whole of `a` or `b`. In arithmetic, the extraction and membership operations are primitive recursive, and PA induction handles internally finite derivations, including codes of nonstandard length in a model. Appendix E.3, p. 107, gives the explicitly typed valuation `L N × Fm± → 2` with sentence inclusion in its atomic equation. The argument is therefore independent of a global separator.

### 3. Strict descent in Lemma 6.8

The fixed numerical pairing is

\[
 \langle a,b\rangle=2^a(2b+1)-1.
\]

It is at least `a` and at least `b`. For the first inequality use `2^a−1 ≥ a`. For the second use `2^a(2b+1)−1 ≥ 2b ≥ b`. PA proves both inequalities.

Right-associated tuple pairing therefore satisfies `tuple_n(d_1,…,d_n) ≥ d_j` for every child of a non-nullary node. The node constructor on p. 42 is

\[
 1+\langle n,\langle r,\operatorname{tuple}_n(d_1,\ldots,d_n)\rangle\rangle.
\]

Each nested pairing preserves the lower bound, and the outer `1+` makes it strict. For arity one, `tuple_1(d)=d`, and the same outer successor gives strict descent even when intermediate pairings attain equality. For arity zero, `tuple_0=0`, there are no children, and the child inequality is vacuous. The node code remains positive. The nullary compatibility condition is `G_{u_0}(r,0)`. This includes the case in which the maximum allowed arity is zero. The parsing recursion can use smaller child codes and reject malformed decompositions without recursive calls at the current code.

### 4. Historical definitions and adoption

The manuscript's preface, p. 4, attributes to Di Paola–Heller's 1987 Definition 4.2 a dominical category with pairwise isomorphic objects and a Turing morphism. It expressly adopts Heller's 1990 definition, weakening the dominical requirement to prodominical structure. Section 2.3, p. 13, spells out the adopted definition as a prodominical isotypical category with binary restriction products and a Turing morphism. Prodominical structure includes the product-zero law. The Turing property uses a total parameter morphism and equality of partial computations.

Section 3.3 separately states the additional section and coproduct hypotheses for the 1987 diagonal theorem. These are not imported into every use of the 1990 recursion-category definition. The manuscript identifies its historical choice clearly. This answer reconstructs the manuscript's framing. The original 1987 and 1990 definition pages were not obtained in full in this reading, so their precise original wording and numbering remain externally unverified here.

## Definition, notation and antecedent audit

| Item | Conclusion |
| --- | --- |
| Universal versus pointwise graph equality | Section 6, pp. 32–33, defines the primed systems by pointwise provable equality. The failure-of-composition claim is explicitly restricted to consistent c.e. extensions of PA. The unprimed construction uses universal provable graph equality. Appendix D's `Th(N)` example concerns the unprimed category. |
| Signature and arity | Appendix A.1 fixes a nonnegative bound `d` and objects `Fun_k,Rel_k` for `0≤k≤d`. Section 6 uses the same bounded convention. For `P_X`, `Rel_0=X` and all other symbol objects are initial. Nullary symbols and `Tm^0=1` are explicitly covered. |
| Formula notation | `Φ` and `Fm` are identified where the general theory changes to the syntax appendix. Section 4.6 explains the abbreviation from presentation subscripts to `X`. Appendix A distinguishes the formula object from its sentence pullback. The typed `j_Xθ_X` is used where a formula-valued atom is required. |
| Variable object | The general variable object is fixed and decidable. The cosheaf variable object is `N_Δ`, distinguished from the universal diagram object `V`. Proposition B.10's failure of decidable equality on that universal object therefore does not obstruct Proposition 10.7. |
| Restriction versus arbitrary splitting | Sections 2.1 and 10 identify `Split` and `Kar`, and Appendix B proves the equivalence needed to transport the cosheaf construction. |
| Endpoint antecedents | Section 10 fixes endpoints `i∈{1,2}` repeatedly where endpoint Turing universality and incompleteness are used. It gives an explicit reason that evaluation at vertex 0 fails to preserve the Turing property. The endpoint claims in Corollary 10.6 and Proposition 10.8 use the corresponding endpoint theories. |
| Theory-object evaluation | Theorem 5.3 states the point hypothesis for the converse and obtains the point from a logical theorem in its applications. The proof transports the generated formula subobject and proves closure of its evaluated sentence subobject. |
| Lifting in comparison | Theorem 3.1 includes the source lift explicitly. Appendix C constructs a counterexample when it is absent and verifies the failure using recursive total source maps. |
| One antecedent failure | second-reading/F1, the undeclared `b` in Lemma 8.9. |

## Editorial basis and scope limits

I personally opened the Stanford report of Knuth, Larrabee and Roberts, *Mathematical Writing*, and read Section 1 and the relevant discussions in Sections 4–5 and 16–17. The principles applied here concern notation introduced at its use, consistent meanings, intelligible prose around formulas, and attention to precise technical statements. Section 4's qualification on definition placement supports retaining the manuscript's informal introduction before its formal development. These principles do not by themselves certify a proof or a historical attribution. The report was consulted independently at https://www-cs-faculty.stanford.edu/~knuth/papers/cs1193.pdf.

I read the bibliography and checked the manuscript's internal uses of its references. Searches reached the 1990 article's publisher and JSTOR listings without supplying the original definition pages. I have not independently reverified every bibliographic claim, the original Miller fixed-point sources, the cited primed-composition result, or the Lean implementation. The arguments supplied in this manuscript were reconstructed as stated. No manuscript file was edited, no peer filing was read, and no compilation was performed by this reader.

The recommendation for v111 is a minor local correction of second-reading/F1. No additional mathematical or expository repair is requested by this reading. A successor with that change still requires exact-artifact verification before this reader can file a clean successor conclusion.
