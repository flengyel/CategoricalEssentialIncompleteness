# Finite supports for signed first-order theories

This investigation began at manuscript commit 88e0884c175919aa835874243530f4eed2ec6ad5. The result now appears in [Proposition 4.9](../../../manuscript/latex/sections/03b-internal-adjunctions.tex), with the proof in [Appendix §A.7](../../../manuscript/latex/appendices/a-syntax-and-theories.tex). The [formalization correspondence](../../../FORMALIZATION_STATUS_V111.md#section-4) records the current Lean coverage.

## Result

Under the hypotheses of Theorem 4.7, if the atom object $X$ has decidable equality and $i_a:a\hookrightarrow X$, $i_b:b\hookrightarrow X$ are disjoint, then $T_{a,b}$ is internally consistent. Thus for such $X$ the generated theory is essentially incomplete exactly when the pair is inseparable. Decidable equality on $X$ suffices because the theorem assumes parameter-stable syntax for **every** atom object. For fixed-signature assumptions the auxiliary list objects used below have to be supplied separately. Neither $a$ nor $b$ need have decidable membership. No global point or separator is assumed.

## 1. Lists from syntax

For any object $A$, take the formula carrier $F=\Phi_{1+A}$. Its grammar contains the atom constructors $*:1\to F$, $\ell:A\to F$ and implication $I:F^2\to F$. Lambek's lemma and extensivity make the constructor inclusions monic and disjoint, with unique decomposition. In this signature the term carrier is $V$. Taking this component and its identity morphism in the two-sorted initial algebra gives the usual formula fold. All this holds in each parameter slice.

Recognize list codes by a simultaneous fold $F\to(1+A)\times 2$. The first component returns the letter on $\ell(a)$ and the absent tag on every other constructor. The second component is true on $*$, is true on $I(u,v)$ exactly when $u$ has a letter and $v$ is a valid list, and is false otherwise. Write $L(A)$ for its true fiber. Constructor decomposition identifies $L(A)\cong1+A\times L(A)$, with nil encoded by $*$ and cons by $I(\ell(a),v)$.

Given a list algebra $[z,c]:1+A\times Z\to Z$, decode by a formula fold with three components: the tag just defined, the validity flag, and a $Z$ component. Give $*$ the value $z$, a valid cons step the value $c(a,\operatorname{decode}(v))$, and every invalid code the value $z$. Restriction of the decoder to $L(A)$ is a list algebra morphism. Conversely, any list algebra morphism extends to the three components by assigning invalid codes $z$. The constructor decomposition shows the extension satisfies the same formula fold equations. Uniqueness of the formula fold proves uniqueness of the list algebra morphism. In $\mathcal D/P$ the given initiality of the constant formula family gives precisely the same construction; the tag and validity folds there are pullbacks of the original folds by uniqueness. Thus the *actual pullback* $P\times L(A)$ is initial for the list grammar over $P$. There is no assumption of exponentials. We shall use $L(X),L(a),L(b),L(L(X))$.

## 2. A decidable finite truth-table predicate

Parameter-stable list recursion supplies concatenation, map, filter by a Boolean test, and conjunction of Boolean tests on the entries of a list. Decidable equality on $X$ gives $\operatorname{mem}:X\times L(X)\to2$ by disjunction down the list. Define $\operatorname{occ}:\Phi_X\to L(X)$ by sending each atom to its singleton, equality to the empty list, negation and quantification to the occurrence list of the input, and implication to concatenation. For each parameter $K\in L(X)$, the singleton interpretation $v_K(\varphi)$ assigns to an atom $x$ the value $\operatorname{mem}(x,K)$, to equality true, to universal quantification the value of the body, and to the propositional connectives their Boolean operations. These form one morphism $L(X)\times\Phi_X\to2$. By parameterized syntax induction its value depends only on the membership values on $\operatorname{occ}(\varphi)$.

Enumerate all subsequences of a list by
\[
\operatorname{choices}([])=[[]],\qquad
\operatorname{choices}(x::J)=
\operatorname{choices}(J)\mathbin{++}
\operatorname{map}(x::{-},\operatorname{choices}(J)).
\]
The result is a list of lists. For $\varphi\in\Phi_X$, $P\in L(a)$ and $N\in L(b)$, set $J=\operatorname{occ}(\varphi)\mathbin{++}i_aP\mathbin{++}i_bN$, applying the inclusions to list entries. Let $C(P,N;K)$ test that every entry of $i_aP$ occurs in $K$ and that no entry of $i_bN$ occurs in $K$. Define $D\hookrightarrow \Phi_X\times L(a)\times L(b)$ by one Boolean test,
\[
 \bigwedge_{K'\ {\rm in}\ \operatorname{choices}(J)}
 \big(C(P,N;K')\Rightarrow v_{K'}(\varphi)\big)=\mathbf t .
\]
The finite conjunction is a list fold; it does not assert the existence of any right adjoint on subobjects.

A family $(\varphi,P,N)$ belongs to $D$ exactly when $C(P,N;K)\Rightarrow v_K(\varphi)$ holds after arbitrary reindexing for all lists $K$ over that family. Indeed, filter $J$ by $\operatorname{mem}(-,K)$. The filtered list is among $\operatorname{choices}(J)$ and agrees with $K$ on every atom in $J$. The first fact follows by parameterized list induction, selecting the appropriate half of the enumeration at each head. The second follows from the filter and membership equations, including repeated labels. The premise tests agree, and syntax induction gives the same value of $\varphi$. Conversely, the parameterized implication applies to each enumerated list. More intrinsically, when the Boolean implication is constantly true on the product of a parameter object with $L(X)$, its finite conjunction on any list of lists is true by parameterized induction. This characterization uses no comprehension for universal formulas.

## 3. Algebra for the rules

The atom and negated-atom maps are monic with disjoint images in $\Phi_X$ by constructor decomposition. They factor through the sentence inclusion, so their signed restrictions into $S_X$ are also monic and disjoint. The copairing of the restricted constructors is monic: its kernel pair decomposes into the two diagonals and two zero cross pullbacks. Thus the signed axiom image $A_{a,b}$ identifies with $a+b$. Its leaves really do carry the tags and their $a$- or $b$-valued labels. No section of an arbitrary regular epimorphism has been used.

Give $D\to\Phi_X$ the inference algebra of Appendix A.4–A.5. A positive leaf at $u$ is assigned $([u],[])$ and a negative leaf at $v$ is assigned $([],[v])$. For both, the Boolean implication follows directly from the defining tests. Assign to logical axioms two empty lists. Each $v_K$ validates the seven logical schemes. In particular, admissible substitution preserves the value by the syntax induction used in Corollary 4.8, now in the parameter slice for $K$: it fixes nullary atoms, makes all equalities true, and quantification retains the value of its body. Generalization retains the supports and the value of the conclusion. For modus ponens concatenate the positive and negative lists of its two premises, respectively. Any $K$ respecting the combined tests respects each of the premise tests. Hence both premises are true under $v_K$, and so is the conclusion by Boolean implication. The characterization in §2 shows that the operations, which are morphisms, factor through $D$ on all parameter families.

Ordinary initiality in $\mathcal D/\Phi_X$ gives a morphism from the derivation algebra to $D$ over $\Phi_X$. Thus every derivation has typed positive and negative supports and its conclusion passes their finite truth table. In particular this argument does **not** assume parameter-stable derivation initiality: the finite truth-table subobject is constructed before applying the single ordinary fold.

## 4. One valuation for both proofs

For a family of derivations $d,e$ concluding $\varphi,\neg\varphi$, let $K=i_aP_d\mathbin{++}i_aP_e$. Both positive supports occur in $K$. Since $a\times_X b=0$, the equality test restricted to $a\times b$ is constantly false. List induction now shows that no member of either negative support occurs in $K$. Both conclusions must therefore be true under $v_K$. By the negation equation the two Boolean injections agree on the parameter object; disjointness and strict initiality make that object initial.

Let $M=T_{a,b}\wedge\nu_X^*T_{a,b}$. Pulling the regular epimorphism from sentence-concluding derivations onto $T_{a,b}$ back once for each of the opposite conclusions gives a regular epimorphic cover of $M$ carrying a pair $d,e$ as above. Its source is initial by the previous paragraph, hence its image $M$ is zero. This is internal consistency in the ordinary subobject lattice.

## Scope and status

If syntax is postulated only for the given $P_X$, one sufficient replacement for the all-object syntax hypothesis is the existence of the indicated parameter-stable list objects and operations. The proof does not establish that the isolated syntax assumption for $P_X$ implies their existence. The criterion is not necessary: the fork example establishes consistency by componentwise finite supports even though its universal atom object lacks internally decidable equality. No general Lean kernel verification of the mathematical argument above is claimed.

## 5. A Boolean-valued alternative

Suppose an internal Boolean algebra $B$ has endpoints $0_B,1_B:1\to B$ with initial equalizer. A morphism $d:X\to B$ that is $1_B$ on $a$ and $0_B$ on $b$ also suffices. Interpret the term sort by $1$, atoms by $d$, equality by $1_B$, and quantification by projection to the value of the body. Boolean implication and complement interpret the propositional operations. The substitution induction of Corollary 4.8 shows that every admissible substitution preserves values. The seven logical schemes take value $1_B$, as do the signed axioms. The fiber of $1_B$ is closed under generalization and modus ponens. The generated sentence theory lies in this fiber; a theorem and its negation would force the two endpoints to agree over the same parameter. Their equalizer is initial, which proves consistency.

In an elementary topos satisfying the syntax and derivation hypotheses, take $B$ to be the subobject of the subobject classifier $\Omega$ fixed by double negation. Meet and negation restrict to $B$, and the join of two fixed truth values is $\neg\neg(p\vee q)$. These are the operations of the Boolean algebra of regular truth values. The morphism $d=\neg\neg\chi_a$ takes value $\top$ on $a$ and $\bot$ on $b$ because $a\wedge b=0$. Thus all disjoint signed pairs give consistent theories in this case, including those on atom objects without decidable equality. The two endpoint fibers of an arbitrary $B$-valued assignment need not cover $X$; this result does not provide a complementary separator.

## 6. Formal verification and remaining question

The accompanying [Lean file](LocalConsistency.lean) proves two categorical implications. A common valuation making both conclusions of any two sentence derivations true suffices to make the theorem and refutation subobjects disjoint. The common valuation may also be supplied after a regular epimorphic cover of the parameter object. Both results are statements about subobjects, so they include generalized elements of every source. Strict elaboration and [independent kernel replay](kernel.log) passed with only the repository's three permitted axioms.

Production declarations already give the generic support fold (DerivationFiniteSupport.collect), membership under concatenation (StableListAlgebra.membership_append), and soundness of the logical axioms for the parameterized Boolean valuation (ParameterizedBooleanValuation.logical_axioms_value). The formal proof still to be supplied is the construction of the list objects from syntax and the finite truth-table algebra in §§1–3 that produces the common valuation in §4. The Boolean-valued alternative in §5 is a mathematical argument and has not been formalized here.

To reproduce the prototype, use the pinned project toolchain with its dependencies built. From the repository's Lean directory run the following in Bash.

```bash
set -euo pipefail
proof_dir=$(mktemp -d)
cp ../docs/research/v111-finite-support/LocalConsistency.lean "$proof_dir/"
lake env lean --root="$proof_dir" -DwarningAsError=true \
  -o "$proof_dir/LocalConsistency.olean" "$proof_dir/LocalConsistency.lean"
lake env bash -c 'export LEAN_PATH="$1:${LEAN_PATH}"; leanchecker -v LocalConsistency' _ "$proof_dir"
```

For a general regular extensive category under the other hypotheses of Theorem 4.7, this argument leaves open whether disjoint signed pairs on an arbitrary atom object always generate consistent theories. In particular a complemented test for equality on $X$ is a sufficient hypothesis in §2, not a necessary condition for consistency.
