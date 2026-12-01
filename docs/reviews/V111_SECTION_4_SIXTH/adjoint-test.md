# Testing the right-adjoint hypothesis in Proposition 4.6

There can be a comparison on sentence derivations for every axiom subobject even when the induced map on subobject orders has no right adjoint. Take both restriction categories to be sets and partial functions. Put $F(X)=X^2$ and $F(f)=f\times f$. This functor preserves restrictions. On total morphisms it induces the regular functor $G(X)=X^2$, which preserves finite limits and sends surjections to surjections.

In both presentations take the two nullary predicates $p,q$ and the empty variable set. Write $S$ for their sentence set. Let $\sigma:S^2\to S$ send $(u,v)$ to $u\Rightarrow(v\Rightarrow u)$. This is an instance of the first propositional axiom scheme, and its syntax determines $u$ and $v$ uniquely. For any $A\subseteq S$, given two sentence derivations from $A$ with conclusions $u,v$, take the nullary logical derivation of $\sigma(u,v)$ among the derivations from $L(A)$. Its conclusion is $\sigma(u,v)$ by construction. This defines the required $p_A$ for every $A$.

Here $L(A)=\sigma[A^2]$. Thus $\sigma(p,q)$ belongs to $L(\{p,q\})$ and belongs to neither $L(\{p\})$ nor $L(\{q\})$. Since $L$ fails to preserve this binary join, it has no right adjoint on the subobject orders. The two commutation identities in Proposition 4.6 still apply. Its last assertion explicitly assumes $L\dashv R$.

Every $\sigma(u,v)$ is a logical axiom, so $L^{\mathrm{th}}$ in this example is constant at the least theory. Its right adjoint is constant at the greatest theory. The example distinguishes the two orders in the proposition.
