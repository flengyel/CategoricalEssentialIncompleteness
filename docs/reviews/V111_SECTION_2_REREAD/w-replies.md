# W · Reciprocal review and final position

**Vote: yes. Editorial recommendation: minor exposition revisions.** Both changes below clarify distinctions used later. Neither requires changing a hypothesis, a theorem, or a proof of the mathematics.

Frozen manuscript commit: `704aa9bcf8f9ca9caf9acf6b85ad512ff50ae039`. The SHA-256 of the 28-file manifest is `9af06eacb7e3b6aa654960c799170acb39d44f668adb11fc336c3e0d60f11590`. The initial W report remains frozen. I read both independent reports after their release.

**W/F1 — the partial inverse of a splitting, §2.1, p. 11.** R asked why totality of the inclusion, forced by the ordinary retract equation \(rm=1_A\), does not already yield the claim for every retract in §2.3. Totality gives \(\overline{mr}=\bar r\). For an ordinary retract, \(mr\) is idempotent. It need not equal its restriction. If \(m:\{a\}\to\{a,b\}\) is the inclusion and \(r\) is the total map to \(\{a\}\), then \(mr\) is constant while \(\bar r=1_{\{a,b\}}\). For a splitting of the restriction idempotent \(e=mr\), the extra equality is \(e=\bar e\). R accepted this disposition. M accepted W’s argument for printing the bridge because Lemma 5.1 uses both kinds of retract. M retains an editorial recommendation of acceptance.

**Final W/F1 insertion** after the equations defining a splitting: “Since \(m\) is total, \(\bar r=\overline{mr}=\bar e=e\), so \(r\) is the partial inverse of \(m\).”

**W/F2 — Heller sections in partial functions, §2.2, p. 12.** M and R asked that the example explicitly characterize a given partial function. I accepted both challenges. Suppose \(s:Y\rightharpoonup X\) chooses a preimage of each point of \(\operatorname{im}(p)\) and is undefined elsewhere. Then \(ps\) is the partial identity on \(\operatorname{im}(p)\), and \(psp(x)=p(x)\) exactly on the domain of definition of \(p\). Conversely \(ps=\bar s\) forces each defined value of \(s\) to be a preimage, and \(psp=p\) forces \(s\) to be defined on every image point. The characterization makes no selection or existence assertion for an arbitrary family of fibers. The next sentence gives a unique section for partial injections. Section 3.3 expressly places the existence assumption on every arrow. The original example explains the injective case adequately and leaves the meaning for a noninjective arrow to the equations. Both challengers accepted the bounded formulation. R recommends printing it with W/F1. M considers it optional.

**Final W/F2 replacement** for the two sentences beginning “In \(\mathbf{Pfn}\), a partial monomorphism”: “In \(\mathbf{Pfn}\), a partial function \(s:Y\rightharpoonup X\) is a section of \(p\) exactly when its domain of definition is \(\operatorname{im}(p)\) and it chooses one preimage of each point there. A partial monomorphism is injective on its domain of definition, so its inverse on its image gives its unique section.”

I accepted M’s and R’s final replies, including their dispositions of my questions about the reader benefit of W/F1 and W/F2. All W/M and W/R exchanges are closed.

## Camera-ready text

I checked the actual two-hunk §2 diff against commit `704aa9bcf8f9ca9caf9acf6b85ad512ff50ae039`. The revised §2 TeX has SHA-256 `4146a4df56423453d22522b2007e8e100783dec3ba64be7a006c33b1c84d52b8`. At lines 80–81 the equality uses totality of \(m\) and the assumption \(e=\bar e\). At lines 212–215 “a partial function \(s\) is a section of \(p\) if and only if” characterizes a given \(s\) in both directions. “Undefined elsewhere” fixes its domain of definition exactly; “If \(p\) is a partial monomorphism” restricts the existence and uniqueness assertion to the injective case. Both edits implement the dispositions. **I accept the revised §2.**
