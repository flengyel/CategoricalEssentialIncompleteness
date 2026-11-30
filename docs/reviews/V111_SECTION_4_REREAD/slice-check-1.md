# Independent check of the finite-support proof

The generic-list induction proves Proposition 4.9 under its stated hypotheses. It removes the atom-occurrence fold, the enumeration of subsequences, and the characterization of a finite conjunction by its behavior after every parameter change. A further reduction dispenses with negative support lists.

## 1. The initial algebra under change of parameter

Write $F=\Phi_X$, $A=A_{a,b}$, and $c:D\to F$ for the initial signed derivation algebra. Proposition 4.9 inherits the all-object parameterized-list assumption of Theorem 4.7. Appendix A.1, lines 117–134 and 183–187, constructs the initial algebra for *arbitrary* ordered rule data in each slice and says that change of parameter preserves its construction. Section 4.6, lines 353–359, invokes that conclusion. This covers $H_A$, whose nullary rule object includes $A$. The rule schemes, their admissibility domains, and the signed summand are all pulled back along the parameter. Finite limits and finite coproducts, substitution, and the syntax constructors are preserved in this change. The signed summand is represented by $a+b$, because the positive and negative constructors are monic with disjoint images and $\mathcal D$ is extensive (A.7, lines 803–809).

Explicitly, for any parameter $B$, the category of formula-indexed objects in $\mathcal D/B$ is $\mathcal D/(B\times F)$. The new rule objects are $B\times R_n$, with $B\times p_n,B\times q_n$ as their structure maps under the slice-product identifications. Premises in a rule share the same parameter. For $\pi_F:B\times F\to F$, the canonical comparison is $H^{B}_A\pi_F^*\cong\pi_F^*H_A$, and $\pi_F^*(D,c)$ is initial for $H_A^{B}$ by A.1. The comparison of endofunctors alone would not establish preservation of initiality. The unparameterized assertion in A.5, lines 640–651, alone would likewise be insufficient.

## 2. Fix the supports before choosing a valuation

The object $F\times\operatorname{List}a\times\operatorname{List}b\to F$ carries the signed inference algebra. A logical axiom gets two empty lists, a positive axiom at $u$ gets $([u],[])$, and a negative axiom at $w$ gets $([],[w])$. Generalization retains the two lists, and modus ponens concatenates corresponding lists in premise order. In each case the first component is the prescribed conclusion. Initiality gives $(c,P,N)$ on $D$. This construction precedes the choice of $K$, and its pullback has exactly the same support coordinates.

Let $B=\operatorname{List}X$. With the generic list $K$ as parameter, syntax recursion gives $v:B\times F\to 2$. The atom at $x$ has value $\operatorname{mem}(x,K)$. Equality is true, quantification acts as the identity on truth values, and the propositional operations are the Boolean ones. Let $C(p,n;K)$ be the finite conjunction of the membership tests for all entries of $i_ap$ and the negated membership tests for all entries of $i_bn$. These maps are parameterized list folds on actual lists.

In $\mathcal D/(B\times F)$, take the true fiber $I\hookrightarrow B\times D$ of the Boolean map
$$
(K,d)\longmapsto C(P(d),N(d);K)\Rightarrow_2 v(K,c(d)).
$$
This is a subalgebra of the pulled-back derivation algebra.

- On a positive axiom the implication is $m\Rightarrow_2 m$, with $m=\operatorname{mem}(i_a u,K)$. On a negative axiom it is $\neg m\Rightarrow_2\neg m$, with $m$ the membership test for $i_b w$.
- Every logical axiom has empty supports. The three propositional schemes are Boolean identities. Reflexivity evaluates to true. Successful substitution preserves the evaluation. It fixes each atom, every equality is true, the connectives preserve equality of values, and a successful quantified result has the value of its unchanged formula or of its successfully substituted body. This is the substitution induction of Corollary 4.8, lines 581–597, in the parameter slice (equivalently with the combined parameter $B\times V\times\operatorname{Tm}_X$). Instantiation therefore evaluates to $p\Rightarrow_2 p$. Equality substitutivity evaluates to $\mathbf t\Rightarrow_2(p\Rightarrow_2 p)$. Quantifier distribution evaluates to $(p\Rightarrow_2 q)\Rightarrow_2(p\Rightarrow_2 q)$ on its admissible domain.
- Generalization preserves supports and the truth value. For modus ponens the combined support condition is the Boolean conjunction of the two premise conditions. Where it is true, both premises evaluate to true at this same $K$, so the conclusion does too. On its complementary fiber the required implication is true. These are morphism equalities, by Boolean decomposition.

Consequently the restriction of the rule map to inputs in $I$ factors through $I$. Initiality supplies an algebra map $B\times D\to I$ whose composite with the inclusion is the identity. Thus $I=B\times D$. This gives a single equality of morphisms. Pullback along any $(K,d):W\to B\times D$ gives the desired implication at that parameter. There is no universal quantification in the subobject construction, and no exponential or power object is used.

## 3. Specialization and descent

For derivations $d,e:W\to D$ of $j_Xs$ and $j_X\nu_Xs$, take $K=i_aP(d)\mathbin{++}i_aP(e)$. Both positive tests hold by the membership and concatenation equations. Decidable equality restricts to the constantly false map on $a\times b$ because its true fiber there is $a\times_X b=0$, and Boolean fibers are complementary. List induction therefore makes each negative test true. Pull back the equality from §2 along $(K,d)$ and $(K,e)$. Both conclusions are true, while the evaluation of the second is the Boolean negation of the first. The map from $W$ to the pullback of the two disjoint Boolean injections forces $W$ initial.

Write $D_S\twoheadrightarrow T_{a,b}$ for the regular-epimorphic part of the sentence-conclusion morphism. Over $M=T_{a,b}\wedge\nu_X^*T_{a,b}$, pull back this cover once along the factorization of the sentence and once along that of its negation. Their fiber product is regular epic over $M$, by pullback stability and composition. It supports the two required derivations and hence is initial. Its image in $S_X$ is zero and is also $M$. This descent chooses no derivations globally.

## 4. Shorter positive-only version and the limit of a pointwise shortcut

For the consistency conclusion alone, take $B=\operatorname{List}a$. Fold only $P:D\to\operatorname{List}a$. Interpret $x$ by $\operatorname{mem}(x,i_a K)$ and set
$$
A(K,p)=\bigwedge_{u\in p}\operatorname{mem}(i_a u,i_aK).
$$
The true fiber of $A(K,P(d))\Rightarrow_2 v(K,c(d))$ is a subalgebra by the same rule check. A negative axiom always has true value, since every $i_b w$ misses $i_aK$ by the preceding disjointness induction. At modus ponens use $A(K,p\mathbin{++}q)=A(K,p)\wedge A(K,q)$. Substitution of $K=P(d)\mathbin{++}P(e)$ proves the requisite truth of both conclusions. Only the positive support list is extracted. This proves precisely the consistency needed by Proposition 4.9. The two-list version additionally certifies soundness for every compatible finite list of labels in $X$.

An equally valid presentation first fixes $W,d,e$, computes their supports, forms $K:W\to B$, then performs the soundness induction in $\mathcal D/W$ with that $K$ fixed for *all* subderivations. Apply the resulting equality to the sections specified by $d,e$. Restricting this argument to global elements would miss the cover used in descent. Refolding each premise only at *its own* support fails even as a proposed subalgebra. In sets, let $a=\{x\}$ and take $y\ne x$. The tentative carriers $(x,[x])$ and $(x\Rightarrow y,[])$ each satisfy their own-support truth test. Their modus-ponens conclusion $(y,[x])$ fails it. These are carrier elements, so the failed closure test gives no counterexample to the theorem. The common extra parameter is what permits modus ponens.

The frozen argument and the replacement give the same consistency conclusion. The replacement uses the stated stability of the signed derivation algebra to shorten the proof.
