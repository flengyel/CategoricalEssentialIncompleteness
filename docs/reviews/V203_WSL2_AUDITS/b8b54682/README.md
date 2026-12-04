# Independent manuscript readings of v203

Two readers independently reconstructed the arguments of *Logical consequence and essential incompleteness in recursion categories* from the 26 LaTeX sources at `b8b5468264b01850c069af39796658233868c551`. Each read the abstract, Preface, §§1–10 and Appendices A–E before consulting Lean, the correspondence or the other reader's report. Each identified 79 numbered results, three numbered definitions and 147 citation occurrences citing 57 works. Reader 1 indexed 714 passages. Reader 2 indexed 777, with independent choices of where to divide an argument. [Manuscript and edition](https://github.com/flengyel/CategoricalEssentialIncompleteness/tree/b8b5468264b01850c069af39796658233868c551/manuscript) · [Source digests](MANUSCRIPT-SHA256SUMS)

| Reader | Reconstruction, inventory and citation supplement | SHA-256 of the original reconstruction manifest |
| --- | --- | --- |
| 1 | [Reader 1 archive](reader-one.zip) | `4dd58d3a6539b61da419b5022df72c5b9168aac8209621f892040b1a32890868` |
| 2 | [Reader 2 archive](reader-two.zip) | `5ddf2bf4e5b6445d075f40f93224d01842d183ba2c25c6b5b9b8d715db51eeb0` |

## Citation checks

Each reader separately inspected the two original articles supplied by Florian Lengyel. Both resolved all five direct citations to these articles in v203. The two supplementary reports have SHA-256 `ab1dbfe563d2e0671e0ea56bd1f56d631ef37b4396120f8c3102a947846d9767` and `f3b18c33e130ae929283aa5ba04b94990cd502e3ac898bcc850c25e4793bfad1`, respectively. Each archive preserves the original reading and the separate checksums of its supplement. [Archive digests](SHA256SUMS)

| Author's PDF filename | Original pages and their use in v203 | SHA-256 of the author's copy |
| --- | --- | --- |
| `boykanpour-elEffectivelyExtensibleTheories1968.pdf` | In §§1 and 8, pp. 56 and 59 specify the coding conditions. Definitions 5–7 and Remark 2 on p. 60 describe the rules and essential consistency. Definition 8 and note 9 on p. 61 give one recursive function on indices for additional sentence axioms, with the inference rules fixed. [Pour-El, *Effectively extensible theories*](https://doi.org/10.2307/2270052) | `4c02e765878da4748d4915dbcf832cb6e82472db08c718102fc2677004320126` |
| `martinAxiomatizableTheoriesFew1970.pdf` | In §1.5.3, Theorem I and its proof on pp. 205–207 give an essentially undecidable theory in the language of one equivalence relation for which every c.e. extension is finitely axiomatizable over the theory. The construction enumerates signed class-size axioms and leaves infinitely many class sizes unassigned. [Martin and Pour-El, *Axiomatizable theories with few axiomatizable extensions*](https://doi.org/10.2307/2270510) | `0fbc8a2a6765790638d7dddd54e616195d2eb6167e2ac05a57627490b1a0beca` |

Reader 2 observed that the auxiliary wording of condition (5) on p. 206 of Martin and Pour-El overstates what their construction establishes about pairwise inequivalent clauses. The supplement gives a counterexample to that wording and checks the finite-generation argument on p. 207 which v203 cites. Both readers found the manuscript citation accurate. [Martin and Pour-El, pp. 206–207](https://doi.org/10.2307/2270510)

The comparison with Lean and the full native receipt belong to the eventual proof revision. The clean whole-paper report count at this manuscript stage is zero. [V203 correspondence at the manuscript commit](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/b8b5468264b01850c069af39796658233868c551/FORMALIZATION_STATUS_V203.md)
