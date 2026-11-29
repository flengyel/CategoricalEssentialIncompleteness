# Referee and mathematical writing review of the corrected v111 proofs

All three independent author-side AI referees concluded that the proofs of Lemma 6.8, the list criterion in Appendix A.1 and Proposition 10.2 contain the required inferences. Each voted **no** on loss of a necessary mathematical inference through compression. They recommended giving the order of recursion when it first matters. Two readers checked the revised text and accepted it. The initial reports judge `727a6d50`. The final source checks and the galley concern `7268039518519cbe4b2538ccfd0bf6ba68711263`. The review did not include a new Lean or Comparator run.

[Reviewed manuscript](https://github.com/flengyel/CategoricalEssentialIncompleteness/tree/727a6d50e2e7f40691514bf6d8a7163f0bbc2410) · [Revised manuscript](https://github.com/flengyel/CategoricalEssentialIncompleteness/tree/7268039518519cbe4b2538ccfd0bf6ba68711263) · [Assignments](assignment.md) · [Frozen file manifest](SHA256SUMS) · [Independent spot-check](spot.md)

## Mathematical and editorial findings

| Passage | Disposition in the revised manuscript |
| --- | --- |
| §6, Lemma 6.8 | The premise function returns the right-associated code in equation (8). On the ordered triple $(0,0,1)$ the required conversion sends 2 to 4. The numbers $d_j$ encode derivations of the premises. Those derivations are processed recursively in premise order before recording the final inference. |
| Syntax in §§6, 9 and 10, and numerical derivations in §8.4 | The text identifies the arguments of each constructor. An implication is encoded by the words for its antecedent and consequent followed by the implication record. The formula-to-path comparison in Proposition 10.2 retains the atom label. For a rule with ordered premises $A,B$, interchanging their derivations leaves the stack in the order $B,A$. |
| Appendix A.1 | The two mathematical readers reconstructed the extension of the action to paths, the empty-source path used in list recursion and the converse construction from syntax. The existing proof suffices. |
| Abstract | The author’s manuscript wording was retained as the reference text for this synchronization. W1’s optional proposal would state the two signs of the axiom generators in the abstract. The corrected proposal and the objections to the original replacement remain in the filings. All seven current representations agree. |
| Appendix E | E.1 states the Lean adjunction's input and distinguishes it from the text's construction from lists. E.3 identifies the general soundness hypothesis and the two numerical representations. E.4 covers arbitrary functions with the specified inverse images, E.5 identifies the implication requiring a point, and E.7 identifies the concrete proof of initiality. All seven subsections were traced to their cited sources. [Detailed comparison](appendix-e.md) |

## Individual reports

| Referee | Initial report | Challenges | Dispositions | Replies |
| --- | --- | --- | --- | --- |
| M1, categorical | [Report](m1.md) | [Challenges](m1-challenges.md) and [supplement](m1-challenges-supplement.md) | [Dispositions](m1-dispositions.md) | [Replies](m1-replies.md) |
| M2, arithmetic and applications | [Report](m2.md) and [citation correction](m2-supplement.md) | [Challenges](m2-challenges.md) and [atom-label objection](m2-terminology-challenge.md) | [Dispositions](m2-dispositions.md) | [Replies](m2-replies.md) |
| W1, mathematical writing | [Report](w1.md), [terminology](w1-terminology.md) and [addendum](w1-terminology-addendum.md) | [Challenges](w1-challenges.md) | [Dispositions](w1-dispositions.md) and [terminology dispositions](w1-terminology-dispositions.md) | [Replies](w1-replies.md) |

The objections established the need to retain the designated subobjects in any proposed abstract edit, identify the role of a point of the theory object in evaluation, specify premise order and preserve the atom label. All challenges received dispositions and replies. The three seats completed all stages, with no maintained dissent or deductions. The random draw selected the image of the first summand of the list object in Proposition 10.2. Direct inspection identified the empty sequence, in agreement with all three filings. [Final mathematical reading](final-m1.md) · [Final writing reading](final-w1.md)

## Published manuscript and Palomar

The fixed edition branch `cei-manuscript-v111-review-20261129` resolves to `7268039518519cbe4b2538ccfd0bf6ba68711263`. The PDF downloaded from that ref has SHA-256 `5264d38fa718f6c66a349348a0030eacbfa21b4ef5ca6435e633a2262fd34e88`, also produced by a clean build from the published ZIP. The paper has 109 pages, 172 labels, 89 bookmarks and 791 internal links. The manifest and all page references in the candidate metadata agree with the rendered paper. Appendix E has 26 Lean source references and two references to the correspondence. Its citations to the previously published v3 record still concern manuscript v72. [Galley](galley.json) · [Metadata](metadata.md) · [Source links](metadata-links.json) · [Palomar synchronization and prior preflights](palomar.md)

The prepared metadata contains the complete 205-word v111 abstract; proof selection is described in the scope and alignment fields. The previous two v111 preflight preparations rejected an archived reporting script before compilation. The candidate adds the required module header to the script and preserves its ten original lines. A static check of all 2,787 tracked Lean files found no remaining header or length failure. There is no Lean, Comparator or Palomar verification receipt for this candidate. The edition branch is distinct from a permanent release tag. A later intake would require checking private attempts, binding the release tag, explicit authorization to resume verification, the candidate replay, independent formal audits, official preflight and separate author consent. The published registration was not modified.

The GitHub repository's separate About field omits “essential” from the paper title. Updating that field requires repository-settings access. The candidate metadata, PDF and README give the full title.
