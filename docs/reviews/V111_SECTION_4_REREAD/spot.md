# Independent spot verification

Assigned snapshot `3819ddeb`. Sources read for these draws were §4 in `03b-internal-adjunctions.tex` and Appendices A.1, A.5 and A.7. No other review findings were consulted.

## Baseline draw Q10 — Proposition 4.9

**Pass.** Write the sentence conclusion morphism as a regular epimorphism $p:D_{A,S}\twoheadrightarrow T$ followed by $u:T\hookrightarrow S_X$, as in A.5, lines 640–655. Here and below $A=A_{a,b}$ and $T=T_{a,b}$. For $m:M\hookrightarrow S_X$ representing $T\wedge\nu_X^*T$, there are factorizations $m=us$ and $\nu_Xm=ut$. Pulling $p$ back along $s,t:M\to T$ yields covers $U\to M$ and $V\to M$. For $W=U\times_M V$, the projection $W\to U$ and its composite $w:W\to M$ are regular epimorphisms. The pullback projections give actual sentence derivations over $W$ concluding $mw$ and $\nu_Xmw$. Their existence requires no section of either cover.

The argument in A.7, lines 826–834, applies to these generalized derivations over $W$. The same valuation makes both conclusions true, so negation gives $\mathbf t !_W=\mathbf f !_W$. The common-value square induces $W\to1\times_{\mathbf2}1=0$, using the two different injections. Strictness of $0$ gives $W\cong0$. The map $0\to M$ is monic by strictness and is regular epic because $w$ is, hence $M\cong0$. This proves the subobject claim including after arbitrary change of parameter. The argument at 03b, lines 629–638 is valid without global proof choice.

## Supplement draw Q1 — generic-list proof of soundness

**Pass with derivation induction in the generic list parameter.** Put $F=\Phi_X$, $L=\mathrm{List}(X)$, and $c:D\to F$ for the initial derivation algebra. Independently of the truth assignment, fold $D$ into the algebra over $F$ with carrier $F\times\mathrm{List}(a)\times\mathrm{List}(b)$. The supports are a positive singleton and empty negative list for a positive axiom, the reverse for a negative axiom, empty for the seven logical schemes, inherited for generalization, and concatenated componentwise for modus ponens. A.7 (lines 803–809) identifies the nonlogical axiom object with $a+b$, which types both singleton instructions. The resulting projections are $P:D\to\mathrm{List}(a)$ and $N:D\to\mathrm{List}(b)$.

In the slice over $L$, A.1 (lines 117–135 and 183–187) gives initiality of $D_L=L\times D\to L\times F$, with structure pulled back along the projection $L\times F\to F$. The reindexed rule objects are $L\times R_n$. The premises of a rule have the same $L$-coordinate. The valuation $v:L\times F\to\mathbf2$ is the syntax fold of A.7, lines 759–768. Define $i:I\hookrightarrow D_L$ to be the true fiber of the Boolean implication
$$
 C(P(d),N(d);K)\ \Longrightarrow\ v(K,c(d)).
$$
The displayed expression is one morphism on $L\times D$. The projections to $L\times F$ make $i$ an arrow in the inference-algebra carrier category. No internal universal quantification or occurrence test occurs in this definition.

For a signed axiom the support test directly implies its truth. For logical axioms the substitution-invariance argument at 03b, lines 581–603 is valid with $K$ as parameter. It makes instantiation and equality substitutivity true. Reflexive equality is true, quantification preserves the value, and the three Boolean propositional schemes are true. Generalization retains supports and value. For modus ponens the concatenated-support test is the conjunction of the two premise tests, by list folding. On its true fiber both premises are true under $v_K$, so the consequent is true by the Boolean implication table. On its false fiber the defining implication of $I$ is true. Thus every inference operation restricts to $I$, and $i$ is an algebra morphism.

Initiality supplies the algebra morphism $h:D_L\to I$. Both $ih$ and $1_{D_L}$ are endomorphisms of the initial algebra, so $ih=1_{D_L}$. Monicity of $i$ then gives $hi=1_I$. It matters that the subalgebra was taken inside $D_L$. Initiality would not imply that a subobject of the arbitrary formula-and-support carrier is the whole carrier.

For generalized proofs $d,e:W\to D$, take the single arrow
$$
 k=(\mathrm{List}(i_a)P d)\mathbin{++}(\mathrm{List}(i_a)P e):W\to L .
$$
Composing the generic truth identity with $(k,d)$ and $(k,e)$ uses the same assignment for both proofs, including when it depends on both. Both positive tests hold by membership in the concatenation. Equality on $X$ has empty true fiber on $a\times b$ because $a\times_X b=0$, so it is constantly false there. List induction gives both negative tests. Thus $v(k,cd)=v(k,ce)=\mathbf t !_W$. For opposite conclusions the preceding cover argument applies. The occurrence list and subsequence enumeration in A.7, lines 760–762 and 769–801 can be omitted. The induction here is on the derivation, uniformly over the generic parameter $K$.

Signed — Codex, independent spot verifier.
