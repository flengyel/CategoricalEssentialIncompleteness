# Quantifier schemes in Hirst and Hirst

In both schemes, the displayed bound variable may be any variable. Writing it as $v$, the conditions are as follows.

- **Axiom 4.** $(\forall v\,A)\to A[t/v]$. Replace every free occurrence of $v$ in $A$ by $t$. The term is admissible if, at every such occurrence, no enclosing quantifier binds a variable of $t$. For example, $y$ is inadmissible for $v$ in $\forall y\,P(v,y)$ when $v\ne y$.
- **Axiom 5.** $\forall v(A\to B)\to(A\to\forall v\,B)$. The side condition is $v\notin\mathrm{FV}(A)$. Bound occurrences of $v$ in $A$ and free occurrences of $v$ in $B$ are allowed.

Holly P. Hirst and Jeffry L. Hirst, *A Primer for Logic and Proof*, 2015 edition. [§2.11, printed pp. 49–50, definition and examples](https://www.appstate.edu/~hirstjl/primer/hirst.pdf#page=55). [§2.12, printed pp. 51–52, schemes and rejected instances](https://www.appstate.edu/~hirstjl/primer/hirst.pdf#page=57).
