# Category-theory referee — reciprocal review

Accept the revised Section 4. The six changes address the peer comments. No required change remains in either file.

I compared both candidates with the frozen sources from commit `7bac3acb581f94ad80756fd722261336fd1f60c5`, read reports E and L and the worked example, and verified these candidate hashes.

| File | SHA-256 |
|---|---|
| 03a-internal-theories.tex | `21d5bc93e19adc6b71fc600b7ebcb17d01fb5a86762947f99758254243741496` |
| 03b-internal-adjunctions.tex | `3b90d24cf72514afca0e26639573ddd85d6a4dcea4075a63913404dd4b15be75` |

1. **Theorem 4.2, reports C and L.** The revised proper-join proof has the correct zero morphism for each domain. Set $Y=\widehat F S$. For $k:FU\to Y$, the equalities $tk=t'k=0_{FU,Y}$ compare $t,t':Y\rightharpoonup Y$ separately with $0_{Y,Y}$ after composition with $k$. Range agreement therefore gives $tr=t'r=0_{Y,Y}$. Commutativity gives $r[t,t']=0_{Y+Y,Y}$. A second use of range agreement, with $r$ and $0_{Y,Y}$ after the copairing, yields $r(t\vee t')=0_{Y,Y}$. If $r=0$ then $k=rk=0$, contradicting $\bar k=1_{FU}\ne0$. Thus the full join is proper. The proof also handles unequal objects $FU$ and $Y$ and makes no join-preservation assertion about $k^*$.

2. **Proposition 4.6, report E.** For arbitrary $q:B\to\Phi_1$, a $W$-indexed label is precisely a morphism $b:W\to B$ over the given premise. A target label at $W'$ belongs to $\mathcal D_2$ and lies over $\sigma_\Phi Gq:GB\to\Phi_2$. The component $\lambda_q$ has domain $K_\Phi H_A(q)$ and codomain $H_{L(A)}K_\Phi(q)$. It preserves the translated conclusion by the slice triangle. The revision avoids assuming that every generalized element of $G|H_A(q)|$ comes from applying $G$ to a source instance. Nor does it presuppose that $q$ is a derivation algebra. This resolves the typing concern.

3. **Section 4.6, report E.** The new reference to the first-order presentation of Section 4.4 supplies derivation algebras for all sentence-axiom subobjects before essential incompleteness is asserted. Introducing $\mathsf L A$ at the first mention of its list object is consistent with Appendix A.1. The change to structural recursion describes Voutsadakis's Definition 3 accurately. These revisions clarify the scope and source without altering a theorem.

4. **Proposition 4.9, reports E and L.** The new formula has domain $Z\times X$: its two components have targets $X$ and $\mathsf L X$, respectively. Taking $Z=W$ for the common proof cover supplies one valuation for both proofs. The lists in Appendix A.7 can equivalently be mapped to $\mathsf L X$ before concatenation, since entrywise inclusion preserves concatenation. This resolves the parameter question.

5. **Worked example for Proposition 4.6.** Squaring preserves restriction and its total part preserves finite limits and surjections. With no variables and precisely two nullary predicates, the sentence constructors distinguish $\sigma(p,q)$ from both $\sigma(p,p)$ and $\sigma(q,q)$. The pair of proof conclusions $(u,v)$ determines the nullary logical axiom instance $u\Rightarrow(v\Rightarrow u)$ over any $L(A)$, including $A=\varnothing$. This defines each required $p_A$ over sentence conclusions. But $L(\{p,q\})$ contains $\sigma(p,q)$ while $L(\{p\})\cup L(\{q\})$ omits it. Hence the order map $L$ has no right adjoint. The example correctly limits this conclusion to subobjects. In fact $L^{\mathrm{th}}$ here is constant at the least theory, since every output of $\sigma$ is logically provable, so it has the constant-top right adjoint on theory orders. This observation confirms the stated scope of the example and requires no change.

Reports E and L identify no conflicting verdict on a numbered statement. Their comments about the frozen wording differ in editorial priority. The precise candidate text resolves each concern without adding a hypothesis to any theorem.
