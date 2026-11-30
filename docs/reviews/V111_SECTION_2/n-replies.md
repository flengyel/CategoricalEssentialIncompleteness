# Referee N | Reciprocal review and disposition

**Final vote: yes. Editorial recommendation: minor revision.** I read the independent initial reports of M and W after all three reports had been filed. The exchange disclosed two wording issues I had not identified: the scope of a section and the use of “Turing object” in Lemma 5.1. Neither affects the proofs examined.

## Responses to M and W

| Finding | N's disposition |
|---|---|
| M/F1, W-01 and N3, totality of the subobject factor | Concur. The equality $n(sm)=m$ and the totality of $m$ establish the only nonobvious type requirement. The converse follows from $dn=n$. |
| M/F2 and N4, prodominical zeros | Concur. A product with a restriction zero has zero restriction, so it is zero. With Heller's ordinary absorbing zeros the product-zero equation in turn gives $\bar 0=\pi_1(1\times 0)\Delta=0$. Either convention works, once identified. |
| M/F3 and W-03, Lemma 5.1 | Concur. A recursion category need not have a restriction terminal object. The lemma constructs it in the completion. Start the sentence with a choice of $\tau:Q\times Q\rightharpoonup Q$ in the source. Reserve the claimed Turing object for the slice, where its hypotheses hold. |
| W-02, scope of “section” | Concur. Heller §6, p. 1261, and Lengyel §4.1, p. 9, define a section of an arbitrary morphism. Giving its equations first also prepares their use for arbitrary morphisms in §3.3. |
| W-CN, scope of N1 and N2 | Accepted. A sentence relating Heller's three types to the single object in §2.3 suffices. A single convention sentence in §2.2 can distinguish the joint-detection property from Lengyel's ambient assumptions. The five-element lattice witness belongs in the review. No new assumption in Theorem 3.1 and no change to its proof or to §3.3 is indicated. W accepted this disposition and closed the challenge. |

M concurred with N1–N4, including the limit on the diamond example and the citation correction below. I confirmed closure to M. My query concerning malformed mathematical typography in the sealed M file was procedural. M supplied a readable companion. It did not affect our comparison of the mathematical statements.

## P-category compatibility

I support the proposal to insert “inducing its given restriction” at §2.2, lines 144–146. Immediately before Proposition 4.5, Cockett–Lack III obtains the restriction from $\pi_1(1\times f)\Delta$ and distinguishes a structure on a category from a structure on a category already equipped with restriction. The forward proof uses the induced restriction. [Cockett–Lack III, §4.2, Proposition 4.5](https://arxiv.org/pdf/math/0610500)

A two-arrow category tests the distinction. Let the hom-monoid of a one-object category be $\{0,1\}$, with composition meet. It has a $P$-structure with meet as the product of arrows and with projections and diagonal given by $1$. The associated restriction sends each arrow to itself. On the same category choose the alternative restriction $\bar f=1$ for both arrows. Then restriction products would be ordinary categorical products. The hom-set from the single object to its square would have to have four elements and actually has two. This invalidates a reading in terms of an unrelated $P$-structure on the underlying category. The conventional, compatible reading of the printed sentence is correct.

## Control 3 rechecked

For a retract $X$ of $U$, the sole equation is $r_Xm_X=1_X$ with $m_X:X\to U$ and $r_X:U\rightharpoonup X$. The composite forces $m_X$ total. The split classical Turing category on computably enumerable subsets of finite powers of the naturals includes $X=\varnothing$ and $U=\mathbb N$. There is no total map $\mathbb N\to\varnothing$; its unique nowhere-defined map is nevertheless a retraction for the unique total $\varnothing\to\mathbb N$. Thus a totality requirement on the retraction would discard an actual example in the cited work. The recovery of the family of applications, using $r_Y\tau(1\times m_X)$, is in initial control 3. [Cockett–Hofstra, §§3.1 and 3.2.2, Theorem 3.4](https://www.academia.edu/31034850/Introduction_to_Turing_categories)

**Citation correction.** The isotype definition cited in N1 is on printed p. 1256, §3, also stated on p. 1253. The typed Turing definition spans pp. 1264–65. The sealed initial report retains its original bytes. The CUNY record identifies Lengyel's 2006 report; the sections were read in the author's project copy, and the CUNY download did not establish byte identity. My vote concerns §2's mathematical reliability for the representative uses checked and does not certify the whole monograph or the formalization. [Heller (1990)](https://doi.org/10.2307/2274486) · [Lengyel (2006)](https://academicworks.cuny.edu/gc_cs_tr/277/)
