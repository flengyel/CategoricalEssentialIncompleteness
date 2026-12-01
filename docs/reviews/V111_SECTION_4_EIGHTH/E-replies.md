# Editorial reply to C and L

I agree with both initial readers that the nine numbered results follow under the printed hypotheses. C identified the missing explanation of restriction zeros in §4.6. L distinguished the two-sorted syntax and the three components of a translation from witnesses to rule preservation. The candidate incorporates both points. None of these changes requires a new assumption.

I verified the final candidate inputs against the requested SHA-256 values and reread the revised assignment and transposition passages.

| Input | SHA-256 |
| --- | --- |
| 03a-internal-theories.tex | 07a34960b8804b4534264d84d9af43d32b47dfb80f51aeaada6009cadc99e228 |
| 03b-internal-adjunctions.tex | 44208d644621484bb0d42dbbb0620f7a3b5681d66cbe6da57042e79bedd62e57 |

**Splitting and range.** Postcomposition with total $m_d$ preserves restriction. The restriction axiom for $F(f)m_e$ then proves the displayed equation, and $r_em_e=1$ yields preservation of restriction by $\widehat F$. Since $a=\operatorname{ran}(f)\le d$, it gives a restriction idempotent on $(Y,d)$. Its image under $\widehat F$ is therefore a restriction idempotent before the proof tests leastness. This resolves the first-use issue in E.

**Scope of the source corollary.** The new sentence in §4.3 accurately says that an inseparable pair on $X$ supplies that particular hypothesis for $(X,1_X)$. The final text gives the type of the total assignment $\theta:(X,1_X)\to S$ in $\operatorname{Split}(\mathscr R)$.

**Slice comparison.** In §4.5, $c=c_{L(A)}$ is now explicitly an object of $\mathcal D_2/\Phi_2$. The component $\lambda_{R_\Phi c}$, the image of the counit component, and the target initial algebra compose as displayed. The transpose is a source-slice morphism $H_AR_\Phi c\to R_\Phi c$. Initiality gives an algebra morphism whose underlying source-slice map has type $c_A\to R_\Phi c$. The final text explicitly transposes this underlying slice morphism. The equation $c_{L(A)}h=\sigma_\Phi Gc_A$ identifies the target-slice map represented by $h:GD_A\to D_{L(A)}$. The premise-label paragraph asserts preservation of the conclusion only, as required.

**Span representation and proof order.** The proof in §5.1, lines 20–38 of 04-theory-extensions, constructs the representing partial map $fm^\dagger$, its inverse correspondence, and composition by pullback. It uses no result from §4.6. The forward reference therefore supplies the asserted equivalence for every split restriction category in which every total monomorphism has a partial inverse. The strict pullback-stable initial object makes $X\leftarrow0\to Y$ a span with monic left leg and ensures both absorption equations. The argument also identifies the pullback used for inverse image and verifies the stable joins. C's concern is resolved.

**Term constructor and universal property.** The term part of the two-sorted syntax endofunctor is the coproduct of the variable summand $V$ and the function-symbol summands. For this signature each of the latter is initial, including arity zero. Thus the inclusion of $V$ into the term part is an isomorphism. Lambek's lemma makes the term component of the initial algebra structure an isomorphism as well. Their composite is precisely $\eta_X$. Initiality subsequently proves uniqueness of the term and formula maps, and monicity of $j_P$ proves uniqueness of the sentence map. The proof checks consistency of the generated theory in $J_{\mathrm{FO}}(P,T)$ at lines 536–541 before invoking the universal morphism at lines 548–556. No circularity remains.

Both wording requests are resolved in the final candidate. I identify no remaining repair. I reviewed the LaTeX candidate and the dependencies named here. I did not compile this candidate or consult formal proof files.
