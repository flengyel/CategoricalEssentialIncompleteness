# WSL2 Codex prompt for a synchronized Palomar release

The v204 publication ref `cei-manuscript-v204-palomar` belongs to the author's CEI repository. It contains the selected PDF, its 26 recursive TeX inputs, the Lean project and its verification materials. The metadata links directly to the PDF on this ref. The 34 proof citations in Appendix E use `cei-manuscript-v204`. Both edition refs must resolve to the same tested SHA before intake and to the source SHA in the public record after registration. The complete edition history and its source archives are maintained on `main`. The author approves intake and public registration separately. [Manuscript permission](../manuscript/NOTICE.md) · [Current WSL2 instructions](CODEX_WSL2_CURRENT.txt)

## Reusable prompt

Replace `<edition>` with the author's manuscript version when authorizing a release.

```text
Use my existing local manuscript <edition> of Logical consequence and essential incompleteness in recursion categories. I authorize committing the synchronized candidate and pushing it to flengyel/CategoricalEssentialIncompleteness on origin/main.

Start in /home/flengyel/src/CategoricalEssentialIncompleteness. Before switching branches or integrating remote changes, locate the requested edition and preserve its tracked and untracked source. Inspect git status, git worktree list, and the local manuscript files. The committed manifest identifies the committed edition. If the requested local edition cannot be found, report the paths checked and stop before changing the manuscript.

Fetch origin. Read AGENTS.md and the release procedure with git show origin/main:docs/CODEX_WSL2_PALOMAR_SUBMISSION.md. Use the author's assigned edition commit, or assemble the preserved local edition if it has yet to be committed. Verify that it includes the changes authorized for registration.

Read the public version history for PALOMAR-2026-11-22-000009 and check the author’s private submission state for pending attempts. Check every proof link in Appendix E against the current edition branch, the cited Lean declaration and the rendered PDF. Preserve the earlier release tags and registry records. Use the selected edition’s abstract, PDF URL and page locators in the candidate metadata. Verify that the PDF ref resolves to the exact candidate commit.

Check the complete PDF, source archive, manifest, correspondence and metadata. If the author has already fixed the edition at a public commit, use that full SHA. If authorized corrections are needed, commit and push them together and record the new full SHA. Bind an unused permanent release tag to the candidate once and verify its remote peeled SHA. Run the WSL2 replay and obtain two independent whole-paper readings on the same SHA under AGENTS.md.

Run the official full Comparator preflight on the candidate SHA with project Lean, configuration Lean/comparator.json and metadata Lean/formalization.yaml. After it passes, obtain my intake approval for that SHA. Submit under the existing ID or resume a matching attempt. Present the complete private review and digest for my registration decision. After registration, verify the public receipt against the candidate. Archive the run, receipt and reports in a separate evidence commit that names the tested commit.
```

## Release procedure

### 1. Establish the source and scope

After locating and preserving the requested local edition, fetch `origin/main` for `flengyel/CategoricalEssentialIncompleteness` and read `AGENTS.md`, `MANUSCRIPT_CURRENT.json`, `docs/CODEX_WSL2_CURRENT.txt` and `Lean/formalization.yaml`. Read the latest public record for `PALOMAR-2026-11-22-000009` and identify its registered source commit and manuscript edition. Preserve the registered snapshot and its tag. When the author has named an edition commit, fetch that commit and use a detached worktree. If the local edition includes changes the author wants registered, preserve and integrate them before fixing the new candidate SHA.

Preserve the names in `Lean/comparator.json`.

| Declaration in `CEIPalomar` | Claim |
| --- | --- |
| `essential_incomplete_iff_inseparable` | Corollary 4.8 in the subobject order, for a disjoint pair whose generated signed theory is consistent. |
| `boolean_assignment` | One closed, consistent, complete extension for all pairs of signed axioms respected by the given Boolean assignment. |
| `exists_inseparable_example` | The existence consequence of Lemma 8.9. The proof uses the PA diagonal pair as witness. |
| `IsNullaryCalculus` | Auxiliary definition identifying the first-order calculus with propositional atoms specified by an object and the stipulated deduction data. |

Use the correspondence selected by `MANUSCRIPT_CURRENT.json` for the candidate edition. In v204 it covers 79 numbered results and three numbered definitions. Theorem 4.7 supplies the adjunction used in Corollary 4.8. Submit the three configured theorems together in one entry. Preserve the account of automation and authorship. Check how the candidate manuscript states Corollary 4.8. The Comparator theorem uses subobjects, and `ManuscriptChecks.essentiallyIncomplete_iff_inseparable_domains` transports it to restriction idempotents.

### 2. Fix the public repository, tag and commit

Read `entries[]` in the [public version history](https://data.palomar-registry.org/versions/PALOMAR-2026-11-22-000009.json) and open the versioned record named by its `path`. The [registration identity](https://data.palomar-registry.org/registration-identities/a8d2dd98a94b44eae06d95174b11fe9890e6677e22986b367290aa47d199481c.json) gives the existing ID and its registered source commits. Check the author's private submission state separately for a pending attempt at the candidate SHA or a competing edition. Resolve an incomplete history or competing attempt before intake. An ordinary revision uses the existing ID and the new candidate SHA. Palomar assigns the version at registration. [Registration and version policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/docs/specification.md#registration-versions-and-publication)

Appendix E cites the proof sources of the selected edition. Check the edition reference and file and line ranges of every citation in the rendered PDF. Resolve every ref used for the manuscript PDF and the printed proof citations on the public repository. Each must equal the full tested SHA. Record the ref names, the resolved SHA and the cited proof ranges. Check the theorem numbers and page locators in the manuscript and metadata.

In the author repository, synchronize `docs/PALOMAR_ABSTRACT.txt` and the parsed `project.description` in `Lean/formalization.yaml` with the approved text for the selected edition. Identify the three selected theorems in `status.scope` and `alignment.statements`, and check their locators against the edition PDF. Record outstanding differences from the paper under `fidelity.divergences`. The registered version keeps its own title, description, manuscript, proof sources and verification evidence. [Official metadata template](https://github.com/PalomarRegistry/PalomarTemplate/blob/main/formalization.yaml)

Check the PDF selected by `MANUSCRIPT_CURRENT.json`, its source archive and the whole-paper correspondence. If the edition is already committed, verify those files at the assigned full SHA. If manuscript corrections are necessary, rebuild the PDF and archive, update the manifest and correspondence, and commit the candidate changes together. Push the candidate when authorized. Resolve the manuscript PDF URL in `Lean/formalization.yaml` and compare its commit and PDF bytes with the candidate. If a dedicated edition branch supplies the URL, keep it fixed at that SHA.

Before the workflow in §3, bind an unused permanent release tag to the candidate and verify its peeled commit on the remote. Preserve earlier tags. [Fixed-tag procedure used for the Došen–Petrić submission](https://github.com/flengyel/Dosen-Petric-Maximality/blob/874ea6bcd775ff21f7a84759f46adc1d3364a954/docs/PALOMAR_V25_CODEX_HANDOFF.md)

### 3. Verify and run the official preflight

In a clean detached WSL2 worktree at the full candidate SHA, run the full replay and complete the two independent whole-paper readings required by `AGENTS.md` and the edition handoff. Retain the kernel receipt, command log and both reports with that SHA. Run the following Palomar-specific checks in the same worktree.

```bash
python3 scripts/verify.py --manuscript-only
(
  cd Lean
  lake build +CEIPalomar.Challenge +CEIPalomar.Solution +CEIPalomar.ManuscriptChecks
  lake env lean -DwarningAsError=true ../scripts/check_cei_challenge.lean
  lake env lean -DwarningAsError=true CEIPalomar/ManuscriptChecks.lean
)
```

Compare the candidate Lean sources and dependency pins with the source commit of the latest registered version. Inspect any differences and run the repository checks they affect. Retain the permitted axioms `propext`, `Quot.sound`, and `Classical.choice`. Apply Palomar’s current source and Challenge requirements to the full checkout. Verify the PDF, the archive and the release links from the published snapshot.

Use `.github/workflows/palomar-preflight.yml`. Check the current [official submission instructions](https://palomar-registry.org/how-to-submit) and [agent protocol](https://submit.palomar-registry.org/llms.txt). The workflow reference and `pipeline_commit` must pin the same supported full pipeline SHA. Use full mode, `palomar-standard-v1`, the wrapper’s 12-character request ID, project `Lean`, configuration `Lean/comparator.json`, and metadata `Lean/formalization.yaml`. With the public repository, verified release tag and candidate SHA set, dispatch the workflow.

```bash
gh workflow run palomar-preflight.yml --repo "$public_repo" --ref "$release_tag" -f "commit=$candidate_sha"
```

Track the matching run through completion. Verify the full candidate SHA and paths in the mechanical report, its passing status and the Comparator outcome. Record the run ID and URL with that report. An earlier run certifies only its recorded commit. If the candidate changes, repeat its verification and preflight under a fresh permanent tag.

### 4. Submit, monitor and register

1. Check the private local submission state for this candidate. Resume a matching attempt. If the candidate is already registered, check the receipt as in step 4. For an ordinary new version submit with `existing_id=PALOMAR-2026-11-22-000009`, the full candidate SHA and the three CEI paths used in preflight.

2. Show Florian the exact public repository, full SHA, configuration path and proposed authorization relationship (responsible author or maintainer). Obtain his agreement to those values as required by the service. For an ordinary submission use Palomar’s documented HTTPS and authenticated `gh` flow: `POST /api/submit`, create the one-use verification tag and secret gist, then `POST /api/verify`. Remove just those temporary artifacts after verification. Store the access token privately outside Git so the session can resume. If the account lacks the required access, hand the sign-in step to Florian.
3. Monitor the submission through verification and review at the intervals in the protocol. Report actionable failures and continue after recoverable errors. Retrieve the actual private review with `GET /api/review`. Show Florian its findings and the returned `review_sha256`. Explain that registration publishes the review and creates a permanent record. Obtain his decision on that review. Recheck the public version history before registration. If another registration has intervened, report the conflict. Upon approval of that review and resolution of any conflict, call `POST /register` with its digest and confirm registration after the registry database merge. If the review changes, present the new review for a new decision.
4. Compare the issued public record and receipt against the approved submission. Verify the entry ID, assigned version, permanent URL, source repository and full SHA, project paths and selected declarations. Resolve the registry’s manuscript link and compare the linked PDF with the candidate manifest. Read the proof links from that PDF, resolve their edition ref on the public repository and verify that its SHA equals the registered source SHA. Check each cited file and line range at that SHA. Report any discrepancy and preserve the released tag and candidate.

Return the receipt, permanent entry URL, manuscript edition, release tag, registered SHA and Comparator run URL to the author. Archive the public verification report and receipt in a later evidence-only commit and identify both SHAs. This records the run performed on the submitted bytes while preserving the manuscript and YAML in the tested commit. Keep access tokens, unregistered reviews and secret status URLs out of committed reports.
