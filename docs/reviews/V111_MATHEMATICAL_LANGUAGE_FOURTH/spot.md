# Independent calculation for the sampled question

Proposition 7.1 uses the inverse of the coding bijection to decode the middle arithmetic witness and the forward bijection to encode an intermediate value of the composite of partial functions.

I used the frozen manuscript with manifest digest `b90bcbf69378078bb4a7fa0d2951cbd4fd9a1e80041a47d79d85de74ba686e09`. Equation (3) on p. 31 gives the graph of composition (`sections/05-syntactic-recursion-category.tex`, lines 78–81). Equation (10) on p. 43 gives the graph of the interpretation after the declaration of the coding bijection (`sections/06-interpretation-in-models.tex`, lines 16–29). The composition argument in Proposition 7.1 follows on lines 40–47.

Let $e\in\mathcal I(X,Y)$, $f\in\mathcal I(Y,Z)$, $M\models T$, $x\in X_M$ and $z\in Z_M$. The interpretation of the graph equation for $\operatorname{comp}(f,e)$ at the codes of $x$ and $z$ is
\[
\exists b\in |M|\quad M\models
 G_e(\gamma_X^M(x),b)\land G_f(b,\gamma_Z^M(z)).
\]

Given this witness $b$, set $y=(\gamma_Y^M)^{-1}(b)\in Y_M$. Its code is $b$, so the two graph conditions say $F_M([e]_T)(x)=y$ and $F_M([f]_T)(y)=z$. This proves inclusion in the graph of the composite of the interpreted partial functions.

Conversely, membership in that composite graph supplies $y\in Y_M$ satisfying both equations. Set $b=\gamma_Y^M(y)\in |M|$. The definition of $F_M$ gives both conjuncts, and this $b$ witnesses the interpreted composite graph. This proves the reverse inclusion. No standardness assumption on $b$ is used.

This calculation was filed without reading the fourth-round referees’ answers.
