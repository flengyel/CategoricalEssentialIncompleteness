# Fifth referee review of v111

The frozen manuscript consists of the full TeX source, README and 109-page PDF in the accompanying manifest. It incorporates the complete fourth-review patch (13 hunks), applied on top of remote main 06290fe65e865ee03dec1ab2bed6a983c02a0152. The coordinator will compare the independently rebuilt edition and its published commit with all these files.

M examines mathematical wording, hidden assumptions and any actual incorrect assertions. W examines terminology, modifiers and definitions in reading order. R compares repeated arguments and tests the effect of possible deletions. Each covers the entire manuscript including Table 1 and Appendices A–E, personally consulting the Stanford report Mathematical Writing, §1 and the applicable later sections, and filing without seeing peer reports. M and W check the central adjunction and both directions of the separation criterion; M and R check the interpretation and comparisons of the numerical, syntactic and uniform constructions. W and R examine repeated statements across the introduction, local proofs and appendices. Each reports the inference it checked, quotes the actual passage for each finding, and distinguishes false mathematical assertions, gaps in justification, ambiguities and optional copyedits. The question for the three voters is whether a finding requires changing the mathematical content of a numbered statement. Two votes decide the panel opinion. A clean finding is admissible; report any unverified proof separately.

All seats independently answer these four determinate questions from the source. One will be drawn uniformly at random after the first filings and assigned to an independent verifier.

1. In the proof of Theorem 4.7, which assignment does restriction associate to a translation, and how are the positive and negative axioms tested?
2. How do Definition A.2 and Proposition A.3 distinguish a closed quantified formula from one with a free occurrence, and which result gives substitution?
3. In the Appendix C comparison, which property of a total source map excludes a lift of a conditional for the specified complementary pair? Give the computation or reduction.
4. In Section 10.3, what operation recovers the nullary formula with label x from a path, and why would an empty premise list alone be insufficient to recover it?

Initial filings are due 20 minutes after delivery. Allow 10 minutes from delivery for challenges, dispositions and replies at their respective stages. Close a stage on receipt of all required filings. A seat loses one point per stage only for silence at a notified deadline without notice of unavailability. No Lean, Comparator or registration exercise is part of this review.

The separate clean builds reproduced the reviewed PDF. The complete frozen set, including the README and all 26 TeX inputs, subsequently matched remote manuscript commit `7c618dc93f8205b2a718011d4b6bfa48f1fca4c6` byte for byte.
