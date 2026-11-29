# Independent second editorial reading of CEI v111

The final revision has no must-fix finding within the editorial scope of this reading.

## Signature and independence

Signed by **deepedit_second**, model **gpt-6.1-sol**, the reader/model identity supplied in the assignment. Filed at **2026-11-29T05:29:05Z**.

I read the actual manuscript independently. Before filing this report I opened no other reader report, referee correspondence, or assertion-correspondence table. The four factual questions below were supplied before this second reading. The parent supplied source references, final artifact identities, and the last Preface wording change. These communications did not supply another reader's findings.

This was an editorial reading concerned with exposition, stated hypotheses, local mathematical dependencies, source attribution, and the printed revision. It does not certify an exhaustive formal audit or a new Lean kernel run.

## Artifact identity

The reading began with the supplied artifacts. Their SHA256 values matched the assignment exactly.

| Initial artifact | Verified SHA256 |
| --- | --- |
| v111 PDF | `51d006561b952370414c22f16f4a0256518a8df7b61c1f3eb986249acf6ca91c` |
| v111 source ZIP | `55c4aa5064cce6a21224462d506487ad9285c003cd87db014efcea224810eab9` |

The final Preface gained the explicit 1987 Section 4 locator and direct adoption of Heller's 1990 definition during this reading. I reread that source and its rebuilt printed page. The parent confirmed the following as final artifact identities.

| Final artifact | Verified SHA256 |
| --- | --- |
| `logical_consequence_and_essential_incompleteness_v111.pdf` | `500273083fc73c8ba38ef4cc78467ba125cf02c54c67aed81fe7cf2f9b7ad73e` |
| `logical_consequence_v111_source.zip` | `2372f3655c01b3f1d112b3799f2fe82d7aba867a52cf871aad63f2030a4a5801` |

The build base was Git commit `7292de0745466f05acf928c3053649127e8ca82c`. The final Preface blob was `a6b38df6b0ccef884fd0e519131fb88642da7ab9`. The publication commit was still being uploaded when filing was requested. This report binds its judgment to the exact final artifact hashes above.

## Coverage

I followed the recursive inputs from `manuscript/latex/main.tex` in the supplied checkout. The reading covered the abstract and Preface, Sections 1–10, the nested arithmetic inputs `08a`, `08b`, `08c`, and `08d` at their insertion point, Appendices A–E, and the bibliography. I also inspected the preamble. A recursive enumeration reached 26 TeX files, all of which matched the corresponding final ZIP members byte for byte.

The source reading included the proofs and surrounding explanations. I concentrated the local mathematical checks on Theorem 5.3, Proposition 8.5, the cylinder-complement and error estimates in Lemmas 9.1 and 9.3, and the range-axiom paragraph in Section 2.1. Elsewhere the reading assessed continuity, notation, statements, and proof exposition at editorial depth.

I compared extracted final PDF text for pages 4, 11, 28–29, 53–55, and 66–69 with the source. I inspected rendered pages 4, 11, 28, 54, and 69. The changed formulas, footnote, theorem hypotheses, and citations were legible on those rendered pages. I read Section 1 of Knuth, Larrabee, and Roberts before the manuscript, with attention to defined variables, self-contained statements, explanatory prose around formulas, and the reader's available context.

## Frozen factual questions and initial evidence

### 1. Cockett–Lack note and historical paragraph

The terminology note is **footnote 1 on printed page 4**, attached to the Preface sentence citing Di Paola–Heller's diagonal theorem. It explains the choice of “restriction idempotent” for a domain and cites Cockett–Lack, p. 227. The note is visible at the foot of the final printed page.

The first paragraph accords with the primary passages inspected. Di Paola–Heller's pp. 594–596 give the dominical-category program for generalized incompleteness. Their Section 4, Definition 4.2, p. 601, defines a recursion category as a dominical semigroupoid with a Turing morphism. The final paragraph explicitly locates this definition and explains the pairwise-isomorphic-object condition. Theorem 8.15, pp. 625–626, and the discussion on p. 628 support the diagonal attribution. Page 629 reserves the incompleteness application for subsequent work.

Heller's Proposition 5.1, p. 1261, describes the additional conditions that make a prodominical category dominical. His Section 9, pp. 1264–1265, defines recursion categories using prodominical isotypes and explicitly changes the earlier dominical definition. The final Preface directly says that the manuscript uses this 1990 definition.

I inspected the original 1987 PDF pages 2–4, 9–10, and 33–37, and the original 1990 PDF pages 11 and 14–15 through the supplied Library references. No claim about an unpublished follow-up is needed by the final wording.

### 2. Direction and point in Theorem 5.3

The implication from essential incompleteness of the constant family \(\widetilde u\) in \(\mathscr C[U]\) to essential incompleteness of \(u\) in \(\mathscr C\) needs no point. A complete consistent closed extension in the base would give such an extension after applying the constant-family functor.

The converse, from essential incompleteness of \(u\) to essential incompleteness of \(\widetilde u\), uses a point **of the theorem object \(U\)**, namely \(\lambda_U:1\to U\). It evaluates an arbitrary parameter-dependent extension at that point. A point of the sentence object alone does not perform this evaluation. The separately assumed logical theorem supplies a point of \(U\) by factoring through \(u:U\hookrightarrow S\).

The printed statement on p. 28 assigns the point hypothesis to this converse. The proof on pp. 28–29 introduces evaluation only after proving the first implication and explicitly transports the rule operations to establish closure of the evaluated theory. The opening paragraph of Section 5 states the same direction with its object called \(T\).

### 3. Cylinder complements, double names, and strict error

The construction takes the complement of the finite union of halting cylinders in Cantor space, refines to a common prefix length, and then applies \(\rho\) to the remaining cylinders. Its set is

\[
K_{e,m,t}=\rho(2^{\mathbb N}\setminus H_{e,m,t}).
\]

Consequently \(z\notin K_{e,m,t}\) means every name of \(z\) lies in the finite halting union. A dyadic coordinate with a second name outside that union keeps \(z\) inside \(K_{e,m,t}\). The finite image boxes use closed dyadic intervals, so their shared endpoints retain this behavior. Compactness then supplies a finite halting cover precisely when all names halt with the same output. The strict lower and upper prefix tests in Lemma 9.1 work for both expansions.

Each distance approximation has error at most \(2^{-N}\). The weighted finite sum and its tail bound give error at most \(2^{1-N}\) for each \(g_e^i\). Combining two such approximations and dividing by four gives error at most \(2^{-N}\) for \(r_e\). Taking \(N=k+1\) gives

\[
2^{-N}=2^{-k-1}<2^{-k}.
\]

The final text prints this strict comparison on p. 69, so it meets the strict precision convention stated on p. 66.

### 4. Range axioms and agreement

For \(r_f=\operatorname{ran}(f)\), the precise sufficient assumptions are

\[
\overline{r_f}=r_f\quad\text{(RR.1)},\qquad
r_f f=f\quad\text{(RR.2)},\qquad
gf=hf\Longrightarrow gr_f=hr_f\quad\text{(RR.5)}.
\]

They imply the remaining equations

\[
\operatorname{ran}(\bar g f)=\bar g\,r_f\quad\text{(RR.3)},\qquad
\operatorname{ran}(g r_f)=\operatorname{ran}(gf)\quad\text{(RR.4)}.
\]

For RR.4, agreement shows that each of the two restriction idempotents fixes the other, giving equality. Agreement and RR.2 also identify the range of each restriction idempotent with itself. Apply RR.4 to \(\bar g\) and use this identity to obtain RR.3. This is the implication asserted by CGH, Lemma 4.12. I checked Definition 2.12, Section 4.11, and Lemma 4.12 in the author-uploaded primary text. The manuscript's paragraph on p. 11 names all three sufficient assumptions. [CGH primary text](https://www.researchgate.net/publication/265194097_Range_categories_I_General_theory)

## Additional requested check of Proposition 8.5

The numeral fiber proof on pp. 53–55 is coherent under the stated hypotheses. PA proves the decidable partition by \(x=\bar e\) and \(x\ne\bar e\), giving \(E\cong1+E_{\ne e}\). Finite extensivity decomposes the slice. Every rule retains the parameter, so the inference endofunctor decomposes with it, including its nullary axiom summand. The proof gives the induced equivalence of algebra categories and explains why its first component is initial. Pullback along the sentence inclusion then gives the displayed square, and stability of regular images gives the theorem fiber. The fixed numeral partition supplies the needed justification for restricting initiality to this fiber.

## Editorial disposition

The revised passages state the hypotheses at the point where they are used, identify the relevant objects, and connect the displayed calculations with explanatory sentences. The final historical paragraph has the requested explicit locators and adoption statement. The selected rendered pages contain the revised content. No further manuscript change is requested by this independent editorial reading.
