# Independent mathematical filing M — Section 3

**Theorem 3.1, Corollaries 3.2 and 3.3, and Proposition 3.4 are sound as stated.** Vote on the four results jointly: **yes**. Individual votes: 3.1 yes, 3.2 yes, 3.3 yes, 3.4 yes. Recommendation for §3: accept as submitted.

Florian Lengyel, *Logical consequence and essential incompleteness in recursion categories*, v111, printed pp. 13–15. Commit `bc3953ac00a53e2a6bb1c1d27d276ed48ae244c7`, manifest SHA-256 `7352f62589663e873a31cee1245849fea8978824fe7d78813c7768e8ff6e8e4f`. Independent first filing, November 30, 2026 UTC.

## A–B. Correctness

**M/F1 — Theorem 3.1, pp. 13–14 (Q1).** With $u=\zeta^{-1}\ell$, the Turing property gives total $g$ for $u\pi_2$. Precompose with $\langle1,g\rangle$ to obtain $\tau\Delta g=ug$ and hence $hg=\ell g$. Products occur entirely in the source. Write $j_k$ for the target injections. Both $F(\varepsilon_i)\chi j_k$ and $\chi\varepsilon'_i j_k$ equal $F(i_k)$ if $k=i$ and zero otherwise, by preservation of zeros and $\chi j_k=F(i_k)$. Thus $F(\varepsilon_i)\chi=\chi\varepsilon'_i$. As $\chi$ is an isomorphism and hence total, and $H=\chi^{-1}Fh$,
\[
F(a_i)=\overline{F(\varepsilon_i)Fh}=\overline{\chi\varepsilon'_iH}=\overline{\varepsilon'_i H}=H^*\varepsilon'_i.
\]
For $E=Fg$, functoriality gives $HE=sE$. Inverse image takes the two separator inequalities to opposite inequalities between $E^*N$ and $E^*P$. Their common value is their meet $E^*(PN)=0$. This uses neither product preservation by $F$ nor a target Turing morphism.

**M/F2 — Theorem 3.1, p. 14, range paragraph (Q2).** For any $E$ with both inverse images zero, $PE=NE=0$ since a map restricts to itself on its domain. Range agreement gives $Pr=Nr=0$, $r=\operatorname{ran}(E)$. Commuting idempotents gives $r[P,N]=0$. Range agreement on the copairing gives $r\operatorname{ran}[P,N]=r(P\vee N)=0$. These implications hold for partial $E$. The parameter $g$ is total by the Turing hypothesis and $\overline{Fg}=F(\bar g)=1_{FU}$. Only to infer $r\ne0$ and then $P\vee N\ne1$ does the proof use $1_{FU}=F(1_U)\ne0$: if $r=0$ then $E=rE=0$, forcing $1_{FU}=0$ by totality. Neither $s$ nor $\ell$ must be total in 3.1. The $\ell_c$ in 3.3 is total by hypothesis. Even in 3.2, where complementarity forces $s$ total since $P,N\le\bar s$, no reflection of totality by $F$ is assumed.

**M/F3 — Corollaries 3.2–3.3, pp. 14–15.** In 3.2 complementarity contradicts the last conclusion of 3.1. In 3.3 the proposed separator $c,c'$ has full join. The two branch equations make $\varepsilon_0\ell_c$ and $i_0c'$ agree after $[c,c']$. Its range is $1$, so agreement gives equality. Interchanging branches gives $\varepsilon_1\ell_c=i_1c$. Total injections give inverse images $c',c$ in that order. The §2 definition of range functor preserves their meet, join and extremes. Applying M/F1's coproduct calculation to $\ell_c$ now supplies exactly the target conditional and lift forbidden by 3.2. Disjointness of the diagonal pair itself comes from $h^*(\varepsilon_0\varepsilon_1)=h^*0=0$.

**M/F4 — Proposition 3.4, p. 15 (Q3).** Yes, a common upper bound $k$ of the two specified branches suffices for the displayed branch equations and totality. The restrictions of the branches are $c,c'$. By the order definition $kc=i_1c$, $kc'=i_0c'$. Taking restrictions yields $\bar k c=c$, $\bar k c'=c'$, hence $1=c\vee c'\le\bar k$. The assumed join supplies such a bound and gives the named morphism. No law distributing composition over joins is used.

**M/F5 — Di Paola–Heller, §3.3, p. 15 (Q4).** In their 1987 article, §8 assumes a recursion category (p. 621). Theorem 8.15 assumes $c^+$-dominicality. Proposition 7.7(i)⇒(ii), p. 617, sends its input domain to the **first** summand. On pp. 625–626 the input is the proposed separator's **complement** $\varepsilon^\perp$, the manuscript's $d$, so $f^*\delta=d$ and $f^*\delta'=c$. The total index for $f$ diagonalizes $f\pi_2$. Its two inverse images of $c,d$ vanish. Di Paola–Heller use Proposition 7.2(iii), pp. 615–616, to pull back $c\vee d$ as a join and derive $1_X=0_X$. The manuscript reproduces this proof and gives separately a second conclusion via $\operatorname{ran}(g)(c\vee d)=0$, hence $g=0$ and $1_X=0_X$. Sections yield ranges since $fs$ fixes $f$ and equality after $f$ implies equality after $fs$.

## C. Scope of the historical claim

The printed Theorem 8.15 has no express $1_X\ne0_X$ clause. The one-object, one-arrow category satisfies the displayed dominical near-product laws, admits the required products and coproducts, sections and a Turing morphism. Its unique arrow is both zero and identity. Both diagonal domains are zero, and $(0,0)$ is a complementary separator. This refutes the unconditional reading of the *original* theorem. The inequality already stated on v111 p. 15 is essential. No correction to v111 is required.

## D. Applications and boundary tests

**M/F6 — Appendix C and downstream use.** In Appendix C, every total source function has a total ordinary recursive extension equal to itself. The recursive reduction $n\mapsto\langle h(n),m\rangle$ takes $K$ to $A$. A target conditional for $(A^c,A)$ is total because these two inverse images exhaust its domain object. Reading the summand of any lift would decide $A$. Likewise a common bound of the tagged partial identities would decide $A$. Thus this example reaches neither the lift premise of 3.1 nor the bound in 3.4, although its domain idempotents have unions. The interpretation argument following §3 uses the same two range agreements at a map with arbitrary codomain. The arithmetic application expressly permits a partial source lift, and the Miller, model and three-point applications supply branch maps in the source. I found no change of variance or new totality requirement at these uses.

## E–F. Decision and limits

No acceptance conditions, confirmed blocker or open inference in §3. I inspected the primary Di Paola–Heller source and read the supplied Stanford CS-TR-88-1193 *Mathematical Writing*, §1 (especially points 5, 10–12), §4, and §§15–17. I applied §1's advice about self-contained theorem statements to the original nondegeneracy issue, and Knuth's §17 handout (p. 36) to the equations for the two summands. Section 3 introduces the orientation in words before it uses those equations. No change to that passage is warranted. Downstream checks concern the use of §3, not independent certification of every later theorem. No Lean execution or manuscript edits. The decision for §3 needs no unavailable material.
