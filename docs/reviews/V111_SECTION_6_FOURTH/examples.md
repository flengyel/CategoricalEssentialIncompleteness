# Independent finite check of Proposition 6.7

The two substitution procedures agreed on every one of 277,536 supported formula triples. They returned the same named formula on 265,986 inputs and both rejected 11,550. All 2,352 separate term substitutions also agreed.

**Frozen text.** Commit 4927bcd26a0b4dfc5f01eb755056c8076729a177, Section 6, Proposition 6.7. In manuscript/latex/sections/05a-internal-syntax.tex, the support predicates appear at lines 347–392, the fold at lines 518–575, and the source and its two fibers at lines 590–612.

## What was compared

The first procedure evaluates the printed constructor rules from the leaves up. It computes the body result even when the enclosing binder will discard that result. The second procedure descends from the root to record the quantifier names enclosing each variable position. It selects a leaf labelled $x$ exactly when $x$ is absent from its enclosing binders. It rejects if one selected position has an enclosing binder whose name occurs in $t$. On success it splices the whole postfix word for $t$ into the original word at each selected position, working from right to left. The comparison checks both the tags and the exact postfix words. The second procedure uses the per-occurrence definition in Harel, Kozen and Tiuryn, *Dynamic Logic*, §3.4, p. 104. [Book excerpt](https://www.cs.cornell.edu/courses/cs6860/2019sp/Handouts/HKT1-3.pdf)

The names were $x,y,z$. The signature had a constant, a unary and a binary function, one nullary relation, two unary relations and one binary relation, together with equality, negation, implication and universal quantification. Term sizes 1–3 gave 4, 4 and 20 terms. The same 28 terms served as replacements. Formula sizes 1–5 gave 1, 12, 89, 484 and 2,714 formulas, including every well-sorted tree of those sizes. Four larger formulas tested branches with different binders and repeated occurrences inside a binary term. Each of the resulting 3,304 formulas was tested against all 84 variable–replacement pairs. The exhaustive portion includes four nested quantifiers over a nullary relation and three nested quantifiers over a unary relation on a variable.

| Selected property of formula triples | Cases |
|---|---:|
| No free occurrence of $x$, success with unchanged word | 210,056 |
| $t=x$, success with unchanged word | 9,912 |
| An outer binder $x$ restores the original word after failure in its body | 1,656 |
| A distinct outer binder occurs in $t$ while $x$ is absent from its body | 26,890 |
| A distinct outer binder is absent from $t$ and propagates a failure in its body | 1,344 |

Rows overlap. Free-variable lists were checked against the ordered, possibly repeated free leaf labels. Every successful output was parsed and checked against its target carrier.

## Binding and support witnesses

Write $P$ for a supported unary relation. In $(\forall x\,\forall y\,P(x))[x:=y]$, the inner formula alone rejects, while the whole formula succeeds unchanged. In $(P(x)\Rightarrow\forall y\,P(x))[x:=y]$, exactly one of the two free occurrences of $x$ sits under the binder $y$, which suffices for rejection. In $(\forall y\,P(z))[x:=y]$, the result is the original word because there is no position for insertion.

For the quantified case in arbitrary finite trees, a binder $y=x$ removes every eligible leaf in its body. If $y\ne x$, the eligible leaves are exactly the body's eligible leaves. The new binder captures a variable of $t$ precisely if this leaf set is nonempty and $y$ occurs in $t$. All pre-existing capture obstructions in the body persist in this case. These observations give the quantified clause at lines 606–612. The atomic and connective clauses follow by collecting eligible leaf positions from the ordered children.

The raw parser recognizes constructor records, numerical labels, arity and argument sorts. Carrier membership additionally checks each label in its assigned variable, function or relation carrier. Write $D=\mathrm{Fm}(\varphi)\land V(x)\land\mathrm{Tm}(t)$. Let $U$ have the constructor tag of a unary relation and a numerical label outside the unary-relation carrier.

| Input with substitution $x:=y$ | $D$ | Raw tag | Admissibility | Relative complement |
|---|---:|---:|---:|---:|
| $P(x)$ | 1 | 1 | 1 | 0 |
| $\forall y\,P(x)$ | 1 | 0 | 0 | 1 |
| $U(x)$ | 0 | 1 | 0 | 0 |
| $\forall y\,U(x)$ | 0 | 0 | 0 | 0 |
| Word containing only the binary equality record | 0 | 0 | 0 | 0 |

The last row fails raw parsing because the stack is empty. The script includes twelve such controls altogether. Both fibers lie inside $\mathrm{Fm}\times V\times\mathrm{Tm}$, with predicates $D\land\mathrm{tag}=1$ and $D\land\mathrm{tag}=0$. Every supported input belongs to exactly one.

**Scope.** The computation checks standard finite trees, one decidable signature, and a postfix representation with symbolic constructor tags. The particular numerical pairing, arithmetical models of PA, internal provability, arbitrary supported objects of the category, and the universal property in parameter slices require separate arguments.

**Reproduction.** Run **python3 examples.py** with Python 3.9 or newer, with assertions enabled. No additional package is required.
