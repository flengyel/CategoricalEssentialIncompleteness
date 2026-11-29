# Independent check of the intermediate code in Proposition 7.1

The inverse of the displayed coding bijection decodes the intermediate value in the proof on p. 43. The printed definition and proposition are correct. The sentence on lines 45–46 attributes decoding to $\gamma_Y^M$, whose declared type is $Y_M\to |M|$ (lines 16–20).

For $e:X\rightharpoonup Y$, $f:Y\rightharpoonup Z$, $x\in X_M$ and $z\in Z_M$, the arithmetic composition law asserts the existence of a code $b\in |M|$ with
\[
 M\models G_e(\gamma_X^M(x),b)\land G_f(b,\gamma_Z^M(z)).
\]
Set $y=(\gamma_Y^M)^{-1}(b)$. Then $\gamma_Y^M(y)=b$ and equation (10) gives $F_M([e]_T)(x)=y$ and $F_M([f]_T)(y)=z$. Conversely, an intermediate element $y$ for the composite of these partial functions supplies the code $b=\gamma_Y^M(y)$. This proves equality of their graphs for every model, including nonstandard models. For a product type $Y=\omega\times\omega$, the intermediate arithmetic code is a single model element, while its decoded value is a pair. This distinguishes the two directions even when coding on $\omega$ is the identity.

A concise replacement reads “An intermediate code $b\in |M|$ gives $y=(\gamma_Y^M)^{-1}(b)\in Y_M$, and conversely $y$ gives $b=\gamma_Y^M(y)$. Equation (10) therefore gives preservation of composition.” Retain the following identity argument. Use the existing equation reference in the source.

The same error does not recur in the other uses of $\gamma^M$ in the paper. Equation (10) encodes both arguments. The range argument on lines 49–57 explicitly decodes its arithmetic witness by $(\gamma_X^M)^{-1}$. The conditional in lines 93–97 uses $\gamma_X^M(x)$ as an arithmetic input to a predicate. The numbering in the Miller category uses its own coding bijections.

The corresponding Lean source distinguishes coded and interpreted carriers. In `Lean/CategoricalEssentialIncompleteness/SyntacticModel.lean:133–142`, composition for the coded functor obtains a member of the intermediate coded carrier from a graph witness and recovers the underlying code in the opposite direction. Lines 317–328 define the equivalence from the recursively interpreted type to the coded carrier; lines 332–338 conjugate each coded partial function by the source coding isomorphism and the inverse target isomorphism. This is a static comparison with the existing file. No Lean build or replay was used.
