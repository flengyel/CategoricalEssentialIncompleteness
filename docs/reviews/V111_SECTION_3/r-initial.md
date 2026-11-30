# Independent report R — diagonal comparison

Seat R (recursion categories and source comparison), *Logical consequence and essential incompleteness in recursion categories*, v111, commit `70117336690c3af8c5bc7103975b698d0fd0e908`. Snapshot manifest SHA-256 `1c5a2fc5955f607fb289c8cb75ad66ca3b2eb930817b5a65df940b1d2a0a109a`. Scope: printed §3 (pp. 13–16), its conventions in §2, the cited 1987 result and the example referenced in Appendix C. Vote on mathematical soundness of §3 as written: **yes**. Recommendation: minor expository revision in §3.3.

## A. Hard blockers

None. The proof of Theorem 3.1 uses only the Turing property in the source. It does not interpret the image of a Turing morphism as a Turing morphism in the target.

## B. Major weaknesses

None. The proof reconstructs as follows.

- **Theorem 3.1.** Set $u=\zeta^{-1}\ell$. Take a total parameter $g$ for $u\pi_2$ and evaluate at $\langle 1,g\rangle$. The two values are $\tau\Delta g$ and $ug$, so $hg=\ell g$. Set $H=\chi^{-1}Fh$, $E=Fg$. Then $HE=sE$. Since $\chi$ is total and intertwines the two coproduct idempotents, $H^*\varepsilon'_i=F(a_i)$. Pulling back along $E$ shows $E^*F(a_0)=E^*N$ and $E^*F(a_1)=E^*P$. The two given inequalities now give $E^*N=E^*P$; their meet is $E^*(NP)=0$. In particular $PE=NE=0$. Range agreement gives $P\operatorname{ran}(E)=N\operatorname{ran}(E)=0$. Commutativity of restriction idempotents, the coproduct property and a second use of range agreement give $\operatorname{ran}(E)\operatorname{ran}[P,N]=0$. By §2.2 the second factor is $P\vee N$. If the first factor were zero, $E$ would be zero, with restriction $F(1_U)$. Nonvanishing of this identity rules out both a zero range and $P\vee N=1$.
- **Corollary 3.2.** A complementary pair has join one. A conditional and its lift would contradict the last assertion of Theorem 3.1. The example in Appendix C allows a target conditional to exist.
- **Corollary 3.3.** The two summand idempotents are disjoint, so their inverse images are disjoint. From the switching equations, $\varepsilon_0\ell_c$ and $i_0c'$ agree after $c$ and after $c'$. They therefore agree after $[c,c']$, whose range is the identity. Range agreement gives equality. Restricting and repeating for the second injection gives the ordered inverse images $(c',c)$. A putative complementary separator has complementary image under $F$, because $F$ preserves the coproduct ranges that compute the joins. Its image conditional admits the given source lift, contrary to Corollary 3.2.
- **Proposition 3.4.** A common upper bound $v$ of $i_1c,i_0c'$ has $vc=i_1c$ and $vc'=i_0c'$, since the restrictions of the two branches are $c,c'$. The restrictions of both branches are below $\bar v$, which must be one. Thus the join, when provided by the stated hypothesis, is total. The zero object in the one-morphism category checks the nonzero proviso in Theorem 3.1 and Corollaries 3.2–3.3: the diagonal pair there is $(0,0)$ and is separated by $(0,0)$.

## C. Minor issues

**R/F1. §3.3, pp. 15–16, “Di Paola and Heller's diagonal argument would give a total $g$”.** The cited consequence is correct. The passage states their choice and coproduct assumptions but skips the place where those assumptions supply the conditional. In the original proof, Proposition 7.7(i)⇒(ii), applied to the complementary member of the separating pair, provides the total morphism with the two inverse images reversed. Definition 4.1 supplies its index. The last three lines of §3.3 instead repeat the target range conclusion of Theorem 3.1. Suggested replacement at the cited inference: “By the proof of Di Paola and Heller's Proposition 7.7, applied to $d$, there is a total $s:X\to X+X$ whose inverse images of the first and second summand idempotents are $d$ and $c$, respectively. Applying the Turing property to $s\pi_2$ gives a total $g:X\to X$ with $hg=sg$, as in the proof of Theorem 3.1. The separator inequalities then give $g^*c=g^*d=0_X$.” Cite pp. 617 and 625–626. The final comparison can name the exact difference: their Proposition 7.2(iii) evaluates the inverse image of $c\vee d$; Theorem 3.1 instead applies range agreement to $[P,N]$. This distinguishes the proofs without repeating the statement of Theorem 3.1. Severity: minor. Evidence: original proof and types.

**R/F2. §3.2 p. 15 and §3.3 p. 16, “diagonal domains”.** The noun is admissible historical terminology under §2.1. In the author's own proofs it makes the reader resolve whether a source object, a partial function's domain of definition, or an idempotent is meant. Use “the restriction idempotents $a_0,a_1$” in §3.2 and “these two inverse images” in §3.3. This is an editorial convention, not a mathematical correction.

## D. Cross-section consistency

The §2 definition of a range functor includes preservation of zeros and binary restriction coproducts. Inverse-image maps need only preserve zero and binary meets in the diagonal part of the proof. Section 3.2 does use preservation of joins by the functor on restriction idempotents; this follows from preservation of ranges and coproducts, independently of preservation of joins by inverse images. Corollary 3.3 could also be applied to the identity functor when $1_U\ne0$; the functorial version is used explicitly with model and oracle functors in later sections, so I recommend retaining its signature.

Appendix C constructs $A=\{q:\varphi_{\pi_0(q)}(q)\text{ halts with even output}\}$, separating the two diagonal restriction idempotents. For an index $h(n)$ of the program that ignores input and returns zero once $\varphi_n(n)$ halts, $n\in K\iff\langle h(n),m\rangle\in A$ for every $m$; thus $A$ is nonrecursive. $A,A^c$ are c.e. relative to $K$. The reversed-tag map is a total target conditional, while any target conditional with these same two inverse images is total and its tag decides $A$. Every total source map is recursive in the chosen codings. Thus the failure of lifting covers all conditionals with the specified inverse images. The same two tagged partial identities have no common upper bound in the source. This is the exact failure relevant to §3.2.

## E. Answers to the four assigned checks

| Question | Answer |
|---|---|
| Q1 | The second summand has inverse image $P$ under $s$, the first $N$. Under $H$ the inverse images instead are $F(a_0),F(a_1)$. The reversal makes the pullbacks equal after $E$. |
| Q2 | No. The second range agreement is applied to the copairing $[P,N]$, whose range is the join. No identity $E^*(P\vee N)=E^*P\vee E^*N$ occurs. |
| Q3 | No. Any common upper bound of these two tagged branches restricts to each branch and is total. The join hypothesis supplies such an upper bound and identifies the displayed morphism. |
| Q4 | Di Paola–Heller Theorem 8.15 asserts recursive inseparability of the two diagonal inverse images in a $c^+$-dominical recursion category. The proof uses Proposition 7.7 for the reversed total conditional, its total Turing index for the equalities $g^*c=g^*d=0$, and Proposition 7.2(iii) for the inverse image of their join. Together with totality this yields $0=1_X$, a contradiction when $1_X\ne0$. The printed theorem omits this nontriviality proviso. Effective inseparability concerns other data in Theorem 8.18 and is not claimed in 8.15. |

R/F1 and R/F2 are expository. Neither is a condition for mathematical acceptance of §3.

## F. Sources and scope

I read the original Di Paola–Heller article, *Journal of Symbolic Logic* 52 (1987), pp. 597–598 (totality and dominical categories), 601 (Definition 4.1), 612 (Definitions 6.1–6.2), 615–617 (Definition 7.1, Propositions 7.2 and 7.7), 621 (standing recursion category) and 625–626 (Definitions 8.14, 8.17, Theorems 8.15 and 8.18). Original scan supplied in the project, DOI [10.2307/2274352](https://doi.org/10.2307/2274352). I consulted Knuth, Larrabee and Roberts, *Mathematical Writing*, Stanford CS-TR-88-1193, §1, especially items 10–12 on connecting formulas and motivating what follows, §4 p. 9 on placing definitions, and §§15–17 on refereeing, particularly Knuth's distinction between minor revision and major revision on p. 36. [Stanford report](https://www-cs-faculty.stanford.edu/~knuth/papers/cs1193.pdf)

Strongest confirmed objection: the missing explanation of how the hypotheses supply the conditional in the historical comparison. The mathematical conclusions survive. No unresolved inference arose within the assigned scope. I did not run Lean or audit unrelated parts of the monograph.
