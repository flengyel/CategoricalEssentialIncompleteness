# W · Section 2 · independent initial report

**Yes.** Section 2 of Florian Lengyel’s *Logical consequence and essential incompleteness in recursion categories*, v111, is mathematically reliable for the uses examined. **Editorial recommendation: minor revision.** Make the total factor in §2.1 explicit, state the scope of a section in §2.2, and align one later use of “Turing object” with §2.3. No change to a result or to the order of the three subsections is needed.

Frozen commit `55c08b3a30583d55076e45c2b2efda75c0b7272e`, manifest SHA-256 `1abce558aaf029ab6af528407fb09e49aab545b9b68dd745945e92c614b096fa`. I checked the manifest against the frozen files and inspected printed pp. 10–13 of the supplied PDF.

## Reading order

| Location | Function and dependencies |
|---|---|
| §2.1, pp. 10–11 | The four restriction identities give domains, inverse images, and their meet and composition laws. Agreement on a range will cancel an arrow on its image in §3. Split domains identify the corresponding total subobjects. The two completions distinguish restriction idempotents from arbitrary idempotents. |
| §2.2, pp. 11–12 | Pairing supplies the diagonal. Copairing and ranges give joins of domains. The coproduct comparison gives join preservation, and the two-label example exhibits failure of product preservation. Local connectedness and weak choice serve the later examples. |
| §2.3, pp. 12–13 | Total parameter maps express the universal computation used in Theorem 3.1. The final paragraph supplies the cartesian recognition criterion used in Lemma 5.1. |

The partial-identity example in §1 motivates the order on domains. The computational description in §1.2 anticipates the Turing morphism. Section 3 puts both to work and gives the formulas for the summand idempotents in its second paragraph. The reversal from the bounds on \(P,N\) to the two inverse images \(N,P\) is intentional. The preview and the theorem agree. Retain this order. KLR §1, points 10–13, calls for connecting calculations to their purpose. The class discussion in §4, printed p. 9, allows a definition to follow its motivating use.

## Findings

| ID and anchor | Difficulty | Recommended wording or disposition |
|---|---|---|
| W-01 · §2.1, p. 11, “the factor is \(sm\)” | Both \(s\) and \(r\) may be partial. The step establishing that the factor belongs to the total category is left implicit. | Replace the sentence beginning “This holds exactly” with “If \(de=e\), then \(nsm=dem=em=m\). Since this composite is total, so is \(sm\). Conversely, if \(m=nk\) in the total category, then \(dm=m\) and hence \(de=e\).” Cockett–Lack I, Lemma 2.2(iii), justifies the middle sentence. |
| W-02 · §2.2, p. 12, “A section of \(p\)” | The preceding sentence binds \(p\) as a partial monomorphism. In §3.3 the same definition applies to an arbitrary arrow. Heller §6, p. 1261, defines a section for an arbitrary arrow and then singles out partial monomorphisms in weak choice. | Change the opening to “For any morphism \(p:X\rightharpoonup Y\), a section of \(p\) is a morphism \(s:Y\rightharpoonup X\) with \(ps=\bar s\) and \(psp=p\).” Keep the next sentence. |
| W-03 · §2.3, pp. 12–13, and Lemma 5.1, “a Turing object of \(\mathscr R\)” | Section 2 introduces “Turing object” in a cartesian restriction category. In Lemma 5.1 the source \(\mathscr R\) is only assumed to be a recursion category. The proof takes a Turing morphism there and obtains the terminal object in the completion. | In Lemma 5.1 write “Choose a Turing morphism \(\tau:Q\times Q\rightharpoonup Q\) in \(\mathscr R\). Then \(T\times Q\to T\) is a Turing object of \(\mathscr C[T]\).” Keep §2.3. Both the chosen map and the resulting object have the types used by the proof. |

Historical convention: Heller §8, p. 1264, gives the joint-epimorphism test for local connectedness in a prodominical context. Lengyel (2006) §3.2, p. 7, includes ranges and binary coproducts in his ambient hypotheses. The printed definition isolates the test. The Miller example, the target in Appendix C, and the coordinatewise category in Appendix D all have those structures. Do not import extra hypotheses into the comparison theorem. In §2.3, Heller §9 allows a Turing morphism \(W\times X\to Y\). In an isotypical category one can transport its three types to a single \(U\) by isomorphisms. This preserves total parameter maps.

## Independent factual controls

1. For \(f=dfe\), the restriction in the full Karoubi envelope is represented by \(\bar f e\). It is total there exactly when \(\bar f e=e\). In partial sets take \(e:\{0,1\}\to\{0,1\}\) constant at 0 and \(f=e\), the identity of \((\{0,1\},e)\). Its ambient restriction is the identity on both points, whereas the restriction in the envelope is represented by \(e\). For a restriction idempotent \(e\), \(fe=f\) implies \(\bar f e=\bar f\). Cockett–Lack I, §2.3.3, Proposition 2.26.
2. In categories with ranges and binary restriction coproducts, preservation of restrictions, ranges, and the coproducts up to their canonical isomorphism suffices to preserve binary joins **of restriction idempotents**. The domains fixing \([a,b]\) are their common upper bounds. Precomposition by \(\chi\) does not change which domains fix the copairing. Zeros are needed to transport disjointness in the complementarity assertion. Products play no part. Already for \(X=Y=1\), the product comparison for \(-\times\{0,1\}\) has two diagonal values in a four-element target. Cockett–Guo–Hofstra, p. 424, and Lengyel (2006), §3.3, p. 7.
3. The retract consists of \(m_X:X\to U\) and \(r_X:U\rightharpoonup X\) with \(r_Xm_X=1_X\). The split monic \(m_X\) is total. The retraction \(r_X\) can be partial. The recognition theorem also asks for cartesian restriction structure and a Turing morphism on \(U\). Cockett–Hofstra, Definition 3.1 and Theorem 3.4.
4. Write \(m:A\to X\) and \(n:B\to X\). Then \(em=m\) since \(rm=1_A\). From \(de=e\), get \(n(sm)=dem=m\). The restriction of a composite is bounded by the restriction of the map applied first. Thus \(1_A=\overline{nsm}\le\overline{sm}\), proving totality of \(sm:A\to B\). The reverse implication is given in W-01. Cockett–Lack I, Lemmas 2.2 and 2.25.

## Sources and scope

I read Heller §§5–6, 8–9 (printed pp. 1260–65) and Lengyel §§3.2–3.3 and 4.1 (pp. 7, 9) in the supplied originals. The remaining direct checks use [Cockett–Lack I, §§2.1–2.3](https://cspages.ucalgary.ca/~robin/FMCS/FMCS_06/RestrictionsI.pdf), [Cockett–Lack III, Proposition 4.5](https://arxiv.org/pdf/math/0610500), [Cockett–Guo–Hofstra, pp. 424, 439–40](https://www.researchgate.net/publication/265194097_Range_categories_I_General_theory), [Cockett–Hofstra, §§2–3](https://www.academia.edu/31034850/Introduction_to_Turing_categories), and [Knuth–Larrabee–Roberts, §§1 and 4](https://www-cs-faculty.stanford.edu/~knuth/papers/cs1193.pdf). I read §§1–3, traced the stated representative uses in Lemma 5.1, the Miller category, and Appendices B–D, and checked the displayed types and calculations in §2. The vote covers the stated section, without a whole-monograph correctness or layout judgment. No changes to the manuscript and no formal verification.
