# Mathematical referee's reciprocal report on the revised §7

All nine numbered results hold in the revised text. The proof of standard soundness now names the matching condition on child conclusions, and the passage after Theorem 7.9 gives separate representative tests for theoremhood and truth.

**Candidate votes.** (1) Does any numbered conclusion require mathematical correction? **No.** (2) Does the revised text require further proof or expository revision? **No.**

I reviewed both peer reports and the changes from CEI v111, commit `2f17b36c28997b29f8bc5eee1b464073e32d3235`, to `sec7/revised.tex`, SHA-256 `66ec6dd809caffcf52f130d2c0e6f67194c591bff02a4a8f25508dbe6296fc9e`. The findings below retain each proponent's numbering.

## Reciprocal dispositions

| Finding | Disposition and reason |
|---|---|
| R/F1, W-F3 and M/F1, Corollary 7.3 | Accepted and resolved. The revised proof identifies the range and coproduct structure of the source and the range, zero and coproduct structures of the target. It specializes the switch to every complementary pair on $\omega$ and verifies the nonzero identity. The symbolic reference to the section on $S_T$ resolves to §6. I sent R and the chair an erratum for the references to §5 in R's initial checks 2–3. |
| W-F1, opening | Accepted and resolved. The numeral $\underline e$ occurs in the syntax of $G_e$ and denotes an element of $M$. The revised text separately locates the quantified computation code in $G_e$ and the intermediate output in the composition equation. |
| W-F2 and M/F2, Lemma 7.5 | Accepted and resolved. The uniquely determined $u$ has type $\mathcal G_{\mathbb N}\mathrm{Adm}$. Thus $\mathcal G_{\mathbb N}(a_F)(u)$ is an actual formula code. By the pullback defining $a_F$, the successful value of $b_F$ is that code with its success tag. |
| M/F3, Proposition 7.6 | Accepted and resolved. Lemma 6.8 constructs $P$, and Theorem 6.9 names its specialization $\mathrm{Prf}_A$. The newly revised lines 345–353 state precisely that the children's conclusions equal the rule's premises in order. R and W independently agreed with this addition. The code represents an externally finite tree in the standard model, so induction applies. |
| R/F2 and M/F4, Theorem 7.9 | Accepted and resolved. The two displayed criteria at lines 540–557 use the same sentence-code representative. The second explicitly evaluates the standard coordinate sentences in $K$. The standing metatheory is set theory with choice, and Łoś in Lemma 7.8 is applied to fixed predicate and graph formulas. These facts settle the scope issue without any definability assumption on $K$-truth. |

**New tests after Theorem 7.9.** Set $D=\mathcal G_{\mathbb N}D_{A,S}$, $S_0=\mathcal G_{\mathbb N}S$, $q=\mathcal G_{\mathbb N}c_{A,S}:D\to S_0$, and $P=\operatorname{im}q\subseteq S_0$. Naturality at $c_{A,S}$ conjugates $\operatorname{Ult}(q)$ to $\mathcal G_Mc_{A,S}$. The identification $\eta_S$ therefore takes the image of $\operatorname{Ult}(q)$ to the image of $\mathcal G_Mc_{A,S}$. Lemma 7.7 identifies the former with the image of $\operatorname{Ult}(P\hookrightarrow S_0)$. The subset criterion gives the first index set $\{i:s_i\in P\}$. Independently, $\iota_{K,\mathcal U}=\eta_S\operatorname{Ult}(\iota_K)$, so that same criterion gives the second index set $\{i:K\models\varphi_{s_i}\}$. Changing the representative changes either test set only off a member of the ultrafilter. Proposition 7.6 gives $P\subseteq\operatorname{Th}(K)$, and the inclusion can be strict. A one-element structure makes $0=1$ true while the empty axiom set has no derivation of that sentence, by soundness in a two-element structure with distinct constants.

## Nine results on the candidate

1. **7.1.** Uniform graph equivalence and interpretation of composition through the bijective numerical coding give the functor. The revised domain, range, zero, union, projection, injection, pairing and copairing passages verify each preservation law.
2. **7.2.** The two explicit complementarity sentences imply that the $\Sigma_1$ switch is total and single-valued in $T$. Odd tags select $c$, even tags select $c'$. The restricted fold has one preimage for each point, making its inverse its unique section.
3. **7.3.** Both inverse images have common source $\omega$. The first pulls back $1+0$ and the second $0+1$. They are disjoint, and the source separator would give precisely the reversed tests ruled out by Corollary 3.3. The source, target, functor, nonzero identity and total switches are specified.
4. **7.4.** $f=dfe$ supplies the support condition and $\bar f=e$ makes the map on the interpreted support total. Along $J_T$ the specified predicates represent terminal objects, products, equalizers, finite coproducts and images in sets. Equivalence transports the assertions to arbitrary split objects.
5. **7.5.** The equal-binder branch overwrites the previous assignment. With distinct binders, absence of a free occurrence makes substitution the identity, and otherwise admissibility permits the induction in the body and makes the term value independent of the bound variable. The successful output has the correct type.
6. **7.6.** All seven schemes and both rules preserve validity in $K$. Standard axiom leaves belong to $\Gamma$. The concrete tree predicate justifies the induction and monicity of the truth inclusion gives the unique factorization. Truth of a standard sentence excludes truth of its negation.
7. **7.7.** Nonempty $I$ preserves the empty carrier, and the subset criterion handles empty equalizers and empty summands. The ultrafilter selects a unique tag. The declared use of choice supplies right inverses of surjections, so image factorizations are preserved.
8. **7.8.** Predicate and graph instances of Łoś give a bijection natural on predicates, including the empty predicate. For two presentations $u:JC\cong B$ and $v:JD\cong B$, the lift of $v^{-1}u$ identifies the two component formulas. Lifting $v^{-1}fu$ for a presentation $v$ of the codomain gives naturality for all arrows.
9. **7.9.** The sources and targets of both maps match. Naturality and preservation of empty pullback intersections imply disjointness of the transported truth subset from its inverse image under negation. Inclusion yields theorem-image disjointness, and Proposition 4.1 turns that statement into the zero partial identity. The two index tests above agree with these constructions. The constant-family test recovers ordinary satisfaction, and a proof family maps to the class of its coordinate conclusions.

The reciprocal exchange resolved all findings. I recommend the revised §7 for the manuscript.

Signed, **M, mathematical and categorical referee**, reciprocal author-side review.
