# Copyedit and referee decisions for v111

The comparison starts with the first v111 on `main`, [9d98cfe5](https://github.com/flengyel/CategoricalEssentialIncompleteness/commit/9d98cfe5004509614ea209b81f484ac0a1e6267d). The corrected edition incorporates all 16 passages in the copyedit review and the additional corrections below.

## Mathematical changes

| Passage | Decision in v111 |
|---|---|
| Theorem 3.1 | For every total $g$ as in the theorem, $r=\operatorname{ran}(Fg)$ satisfies $r(P\vee N)=0$. If $F(1_U)\ne 0$, then $r\ne 0$. The proof now types the zero copairing as $0_{FU+FU,FU}$. The strengthened range argument also applies in Corollaries 3.2–3.3 and Theorem 4.2. Theorem 4.2 still uses preservation of joins by $\widehat F$ to obtain the source conclusion. Corollary 4.3 retains preservation of binary joins by inverse image along total morphisms. |
| Lemma 6.4 | The binary $\Sigma_1$ relation $L(x,w)$ may be partial or many-valued. The number $m$ of alternatives is a fixed nonnegative integer. For $m=0$ precisely the sequences of length zero satisfy the condition. The primitive-recursive constructor reader supplies $L$ in the application. |
| Abstract and §§1.1, 1.3 | The two signed bounds apply to “each such assignment” from which a translation is obtained. At first use, $r:X\rightharpoonup A$ and its restriction idempotent $\bar r:X\rightharpoonup X$ are typed. The abstract identifies the constant family of a consistent theory. Section 1.3 gives the family $1_H\times t$. |
| §1.5.3 and Table 1 | The introduction distinguishes Smullyan’s two-variable coding from a section at fixed parameter. The comparison with Murwanashyaka, Pakhomov and Visser uses the same disjoint c.e. pair. Jeřábek’s degree assertion concerns consequence from finite premises. At the fork, $k:S_{\mathrm f}\to S$ retracts the propositional inclusion $j:S\to S_{\mathrm f}$, and conservativity is stated for the sentences $j(\varphi)$. Table 1 supplies the three references for parameter-dependent axioms. |
| Theorems 5.2–5.3 | For the span $X\xleftarrow{m}A\xrightarrow{f}Y$ with $ipm=qf$, the factor through the pullback is $\langle pm,f\rangle:A\to T\times_U Y$. The two ordinary adjunctions have natural hom-set bijections. Theorem 5.3 states the inherited initiality hypothesis for every axiom subobject $A\hookrightarrow P\times S$ over $P$ in each slice $\mathcal D/P$. |
| §6.2 and Lemma 8.9 | The parser records the constructor arguments in order. The proof of Lemma 8.9 distinguishes a negative-axiom leaf from the numerical label it carries. |

Appendix E.7 identifies the two equations of the derivation fold by name, `printedFold_conclusion` and `printedFold_constructor`.

## The sixteen reviewed passages

| Passages | Corrections |
|---|---|
| §§1.1, 1.4, 1.5.4 | The separator assigns truth values to the atoms of $P_X$. A partial function between objects of $\mathcal E_a$ is a morphism exactly when one program computes that function from every binary representation of $a$, with common values and halting domain. The idempotent on the restriction terminal object is distinct from both zero and the identity. |
| Theorems 5.2 and 5.3 | The right leg of the span factors through the pullback. The final no-total-extension assertion ranges over the qualifying extensions $u$. |
| §§6.3, 7.4, Corollary 8.4 and §8.6 | Either failed parse sets $b=0$. The construction keeps the values of the family on the specified set. Corollary 8.4 fixes a consistent c.e. extension $T$ of PA and quantifies over its further consistent c.e. extensions. In §8.6 a separator would separate every class in the first union from every class in the second. |
| §9.2, §10 opening and Theorem 10.4 | The geometric sum runs over all $n\geq0$. Endpoint consistency refers to the constructed theory. Theorem 10.4 names the logical axioms and both signed atomic axiom families in its leastness assertion. |
| §A.5, Proposition B.2, §B.4 and Proposition C.1 | The seven axiom-scheme morphisms have a copairing. The descended morphism is the unique $v_j:Z_j\to W_j$ with $v_j q_j=u_j$. Equation (34) compares each endpoint output with its corresponding projection of the central output. The partial identity in Proposition C.1 is the range of $f$. |

## Wording and proposals left in the review

The preface uses “partial recursive functions,” and §1.5.3 identifies the arithmetical statement (3) of Di Paola and Heller with its hypotheses. The preface retains the author's historical sentence in the form “Their proposed treatment did not appear.” American spelling is consistent in the running prose. The title page includes the author's email.

The comma after “In 1987” is included. “A domain in this sense” stays together. The page 27 detail shows clearance between the subscript in $1_{\mathscr C}$ and the following period. Its spacing is retained. The abstract continues to state the left adjoint to the theorem/refutation functor.

The two-element endpoint model proving strictness of $T_{\mathrm f}\leq k^*T_{\mathrm p}$ remains in the referee report. Proposition 10.8 states the inclusion and the equality $j^*T_{\mathrm f}=T_{\mathrm p}$. The three v108 referees filed their reports, challenges, dispositions and replies. The subsequent v111 copyedit review gives a consolidated list of findings without individual completion records. [Referee synthesis](V108_REFEREE_AND_WRITING/synthesis.md) · [Endpoint model](V108_REFEREE_AND_WRITING/jerabek.md)

## Verification

A second reader reconstructed the revised statements from the manuscript and checked the morphism types, quantifiers, slice-initiality hypothesis and empty-family case against the proofs. The manuscript verifier passed. A clean extraction of the archived source reproduced the published PDF byte for byte. [Manuscript receipt](../V111_MANUSCRIPT_VERIFICATION.json) · [Artifact hashes](../CODEX_MANUSCRIPT_V111_HANDOFF.md)

All 2,705 tracked Lean source files, the toolchain pin, Lake configuration and manifest, and Comparator configuration matched the first v111 commit. The following ten modules passed individual kernel replays with `lake env leanchecker -v` under the repository toolchain. Each module name has the prefix `CategoricalEssentialIncompleteness.`.

| Passage | Modules replayed |
|---|---|
| Diagonal comparison and its logical consequences | `V46Comparison`, `V46ComparisonChecks`, `V46LogicalComparison`, `V46LogicalChecks` |
| Lemma 6.4 | `V46FiniteSigmaOne`, `V46SelectorGraph`, `V46FiniteSortAndGraphChecks` |
| Theorem 5.3 | `V46AssociatedIncompletenessChecks` |
| Evaluation and the Turing morphism at the fork | `V46ForkTupleEvaluation`, `V46ForkTupleTuring` |

Lean also checked the empty-family equivalence in every model of PA. The five finite-sequence declarations audited for this case use only `propext`, `Classical.choice` and `Quot.sound`. The full WSL2 replay and official Comparator preflight remain pending for the corrected manuscript.
