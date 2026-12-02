# WSL2 recovery on 2 December 2026

The fetch advanced `origin/main` from `d4c38076c56c04720c20d27bf6a9f4f4c6e0479a` to `23b9e2bece31b3b774221396dff1e4ce82336b08`. The latter commit adds the recovery instructions, the scoped launcher and the pointer in the WSL2 instructions. Both revisions and the published edition at `65c9fe0b87aff149539bd8ea8c0aa83b5b8d2a6d` have LaTeX tree `f843ead0d0f6920a1d938cf5a40209373bd0c323`. After the backup, the proof worktree fast-forwarded to the fetched commit. [Author’s recovery instructions](../../CEI_V197_WSL2_RECOVERY_6GB.md) · [Published manuscript receipt](../../V197_MANUSCRIPT_VERIFICATION.json)

## Recovered files and reports

At inspection, local main and the proof-recovery and assertion-integration worktrees had HEAD `d4c38076c56c04720c20d27bf6a9f4f4c6e0479a`. The earlier formalization worktree had HEAD `491f26232df89b433ba5a43cf6f711966b24e0ae` and twelve untracked proof files. The integration tree had four unstaged import edits and 58 untracked files. The two independent audit archives were present there. The recovery record includes the branch, HEAD, status and separate staged and unstaged binary patches for all 50 registered worktrees. A copy outside the worktrees at `/home/flengyel/src/CEI-v197-recovery-20261202T162847Z` contains the recovered proof files, audit reports, compiler logs and checksums. Each of the 4,471 copied files was compared with its original by SHA-256 and checked again in the durable copy. The two reports name the revisions and source sets they examined. [First and second readers’ reports](../V197_WSL2_AUDITS/README.md)

The six focused checks at `d4c38076c56c04720c20d27bf6a9f4f4c6e0479a` exited zero. The subsequent invocation of `bash scripts/verify-edition-wsl.sh d4c38076c56c04720c20d27bf6a9f4f4c6e0479a` created `.codex-work/CEI-verify-d4c38076c56c-vgIROf`. Its native verification record stops after the Lean version and axiom-parser tests, and its exit-status file is empty. The outer service wrote zero as Debian was stopping. The edition driver has no final exit status or complete transitive axiom report. This was an interrupted full replay.

## Local disk use

Disk allocation was measured before building. The Debian filesystem had 470 GiB available. At the pre-interruption proof commit, 3,003 tracked Lean files have 19,671,108 bytes of Git content. The proof-recovery worktree’s `Lean/` directory occupied 12,862,435,328 allocated bytes, including 12,836,179,968 bytes in `.lake`.

| Directory relative to `Lean/` | Allocated bytes | Contents |
| --- | ---: | --- |
| `.lake/packages` | 8,293,564,416 | Sixteen pinned packages and their builds |
| `.lake/packages/mathlib` | 7,251,382,272 | Mathlib checkout and cached artifacts, including 6.1 GiB in its build library |
| `.lake/build` | 4,536,782,848 | Project library and compiler outputs |
| `.lake/build/ir` | 3,503,968,256 | Lake produced 2,906 module setup JSON files with 3,243,308,887 bytes of content, alongside generated C files |
| `.lake/build/lib` | 1,032,810,496 | Project library artifacts |

The rows for child directories are included in their parents. The two other v197 proof worktrees also have separate Lake directories. The earlier formalization tree’s `Lean/` occupied 12,730,875,904 bytes and the integration tree’s occupied 12,862,820,352. The interrupted detached `d4c38076` replay occupied 8,042,618,880 bytes under `Lean/`, and the `491f2623` replay occupied 8,052,723,712. Thirty-nine registered worktrees have distinct Lake directory inodes. One `du` invocation across those directories, counting shared hard-linked files once, reported 287,172,321,280 bytes. These are allocated sizes. They do not give a reclaimable-space estimate.

## Memory probe and the interrupted declaration

The temporary launcher was extracted with `git show origin/main:scripts/run-kleene-limited.sh`. Its Git blob is `35e88a27c9b3885d097e791e3acdb515d28a4227`. The user-manager probe with `/usr/bin/true` succeeded in `/sys/fs/cgroup/user.slice/user-1000.slice/user@1000.service/app.slice/cei-kleene-v197.scope`. It printed `memory.max=5999996928`, `memory.swap.max=0`, a peak of 1,892,352 bytes and zero OOM events. The launcher checks the limits again before each command.

The last pre-restart worker attempted `lean -DwarningAsError=true -o …/V46KleeneSystemCoordinatesPA.olean CategoricalEssentialIncompleteness/V46KleeneSystemCoordinatesPA.lean` with source SHA-256 `3fa4ae191256c726e860599642edde8d66bdbe261e8c7ff0d3d6f24927cd1c20`. Its compiler log contains zero bytes. The worker produced neither an object nor an exit record for this command. The last recorded success was the preceding prime-enumeration file at `dfbb521dc886ca947613a4f972229dc451225de51c337c23be6a8f643228d754`. The approval-screen memory observation supplies no per-declaration evidence.

After the scoped import build, the original source through line 63, including the variable prime-coordinate projection, passed. Adding the next theorem, `coordinate_lt`, reproduced a recursion-depth error at line 66. Its simplifier used an equality whose right-hand side contains the input it rewrote. The replacement composes the factorization with the zero-product equality and applies the positivity theorem for the symbolic prime power. This isolates an error in the recovered text independently of the missing diagnostic from the interrupted run.

The next full attempt also isolated the interpretation of the length formula. Its original proof made the kernel expand the entire recursive counting formula inside a diagonal substitution. First interpreting the substitution with a formula parameter, then applying the separate equation for the counter, keeps that term symbolic. The final-coordinate proof similarly applies the equations for length, predecessor and prime coordinate. The resulting `coordinates_PA` proves unique existence of all three coordinates and the last-equation law at arbitrary internal arguments. On ordinary naturals, `finalEquation_nat` gives precisely the existing last equation of the raw system. The prime-product recursion also recovers the entire initial segment of its prime-power tuple. The full coordinate file passed strict elaboration with a peak of 361,746,432 bytes and its separate kernel replay passed with a peak of 295,342,080 bytes. Each run recorded zero OOM events. [Arithmetic proof](../../../Lean/CategoricalEssentialIncompleteness/V46KleeneSystemCoordinatesPA.lean) · [Typed statements](../../../Lean/CategoricalEssentialIncompleteness/V46KleenePrimeCoordinatesChecks.lean) · [Commands, pin revisions, memory events and axiom reports](WSL2_RECOVERY_KERNEL.json.gz)

## Downloaded build guards

The author’s `CEI-v197-build-guards.patch` has SHA-256 `af2d37358d4a8a8290635c10310df8fece366868edc40ffed4a3bef66fc6c51a`. The seven-file patch applied in a scratch checkout of `bf5fa44f200bda4d474ea86910edd44f20e3cb34`. Its three guard tests, six axiom-parser tests, four shell syntax checks and manuscript verification passed. The patched launcher passed its own nested probe with a 5,999,996,928-byte limit, zero swap and peak usage of 1,781,760 bytes.

Two integration tests exposed defects. When the recovery launcher invoked the patched edition wrapper, the inner launcher tried to create the already active `cei-kleene-v197.scope`. The wrapper exited 1 before the fetch. The cold disk check exited 0 with 468.74 GiB free on the checkout filesystem and 7.65 GiB on the filesystem containing a symlinked Mathlib checkout. Its cold threshold was 20 GiB. The resumed formalization uses the fetched recovery launcher with Git blob `35e88a27c9b3885d097e791e3acdb515d28a4227`. [Recovery instructions](../../CEI_V197_WSL2_RECOVERY_6GB.md)

## Interface and manuscript checks on the resumed proof work

The five checks requested for v197 passed on proof revision `c54322a1bc2c2b6aecdc4a64bee0d972787d39fd`. The axiom-parser tests and manuscript verification each exited 0. Lake built `CEIPalomar.Challenge`, `CEIPalomar.Solution` and `CEIPalomar.ManuscriptChecks`. Lean also checked the challenge script and the manuscript check module with warnings treated as errors. The receipt records each command, its output, the sixteen package revisions and the manuscript tree. The three native invocations ran under the probed 5,999,996,928-byte limit with zero swap. [Five-command receipt](INTERFACE_CHECKS_C54322A1.json.gz)
