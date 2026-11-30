# Heller’s zero law in §2.3

In a restriction category with binary restriction products and a family of zeros absorbing under composition, Heller’s product law is equivalent to the restriction-zero law. The calculation in §2.3, lines 215–220 of the manuscript at `704aa9bcf8f9ca9caf9acf6b85ad512ff50ae039`, is valid in both directions.

For the forward implication, fix \(z=0_{X,Y}:X\rightharpoonup Y\). Consider the composite

\[
X\xrightarrow{\Delta_X}X\times X
\xrightarrow{1_X\times z}X\times Y
\xrightarrow{\pi_1}X.
\]

The first two arrows compose to \(\langle 1_X,z\rangle\). Its first projection is \(1_X\bar z=\bar z\). By the product law the middle arrow is \(0_{X\times X,X\times Y}\), so absorption gives \(\bar z=0_{X,X}\).

Conversely, fix \(f:X\rightharpoonup Y\) and \(z=0_{A,B}:A\rightharpoonup B\). Put \(D=X\times A\), with projections \(p:D\to X\) and \(q:D\to A\). The product is \(h=\langle fp,zq\rangle:D\rightharpoonup Y\times B\). Absorption gives \(zq=0_{D,B}\), whose restriction is \(0_{D,D}\) by assumption. Thus \(\bar h=\overline{fp}\,\overline{zq}=0_{D,D}\), and \(h=h\bar h=0_{D,Y\times B}\).

Heller defines the domain by the first projection of the pairing in §5, p. 1260, and requires composition on both sides and product with a zero to give zeros in §5, p. 1261. The manuscript states the needed projection, pairing and product equations in §2.2, lines 131–144.
