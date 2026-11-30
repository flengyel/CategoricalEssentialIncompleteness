# Findings and dispositions

The readers worked independently on the same 28 manuscript files at commit `704aa9bcf8f9ca9caf9acf6b85ad512ff50ae039`. The [assignment](assignment.md) fixes the scope and four factual questions. The SHA-256 digest of the [snapshot manifest](SHA256SUMS) is `9af06eacb7e3b6aa654960c799170acb39d44f668adb11fc336c3e0d60f11590`.

| Referee | Independent filing | Reciprocal responses | Vote on soundness for the uses checked |
|---|---|---|---|
| M, restriction categories | [Initial report](m-initial.md) | [Dispositions](m-replies.md) | Yes. Accept; both explanations would help. |
| R, recursion categories and downstream proofs | [Initial report](r-initial.md) | [Dispositions](r-replies.md) | Yes. Minor expository revision. |
| W, mathematical writing, notation and definitions | [Initial report](w-initial.md) | [Dispositions](w-replies.md) | Yes. Minor expository revision. |

All three reconstructed the partial inverse in a splitting. They distinguished its equation $mr=\bar r$ from the equation $rm=1_A$ for an ordinary retraction. All endorsed making the former identity explicit before the order isomorphism with represented subobjects. An ordinary total retraction onto a singleton provides a concrete test of the distinction.

W proposed interpreting the two equations for a section in partial functions before specializing to an injective partial function. M and R checked the quantifiers. The revised sentence gives necessary and sufficient conditions on a specified partial function $s$. It makes no assumption that a selector exists for an arbitrary family of preimages. For a partial monomorphism in partial functions the preimage of every point of the image is a singleton, so the section exists uniquely. M regards this example as optional for acceptance; R and W recommend it in view of §3.3. R also checked M’s multigraph example: the copairing of the two vertex restrictions has an edge-free domain while the least receiving induced subgraph contains the edge. Two homomorphisms can agree on the vertices and differ on the edge. This supports the distinction between having a least receiving idempotent and satisfying the range agreement law. The example stays in the review record. All challenges were answered and closed. Each participation score is zero.

After the initial filings, question 3 was [drawn uniformly](draw.json). The [independent answer](spot.md) agrees with the three initial filings in both directions. The restriction of an absorbing zero is zero by the product-zero equation and the projection formula. Conversely the product of any morphism with a restriction zero has zero restriction and hence is zero. The coordinator also checked the proofs by hand and [tested the restriction identities on partial maps](finite_checks.py). The finite test is supplementary to the general arguments.

This is an author-side review of §2 and the specified downstream uses. It includes a comparison with the cited sources and a check of the revised text. No claim of new formal verification is made.
