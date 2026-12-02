# WSL2 recovery and the 6 GB limit for the Kleene proof

Resume the v197 Lean formalization after Debian was terminated on 2 December 2026. Recover the latest local proof and audit work first. Run every command that can elaborate the Kleene reduction under one aggregate limit of 6,000,000,000 bytes, with zero swap for that job. Keep the manuscript at `65c9fe0b87aff149539bd8ea8c0aa83b5b8d2a6d`. The existing hold on Comparator preflight, release tags and Palomar continues.

## Recover the worktrees

1. Start in `~/src/CategoricalEssentialIncompleteness`. Record the current branch and HEAD, `git worktree list --porcelain`, and the processes running since Debian restarted. Discard the old termination request for PID 685586.
2. Inspect `.codex-work/v197-assertion-integration` and the other worktrees in the listing, including `v197-proof-recovery` and `v197-formalization` if present. In each relevant tree record the full HEAD, staged and unstaged differences, and untracked source and report files. Check for `docs/reviews/V197_WSL2_AUDITS/README.md`, the individual readers’ reports and the last Kleene worker log. The approval screen showed a Lean process reported at 13 GiB. Recover the command, source file, declaration and last diagnostic from disk. A run without a recorded exit status is interrupted.
3. Before integrating, preserve the staged and unstaged patches separately and copy untracked proof sources, reports and relevant logs to a fresh directory outside the affected worktrees. Compare the copies with their originals. Leave the existing worktrees, caches and receipts in place. Fetch `origin` and compare its head with the recovered state. The remote proof revision seen before this handoff was `d4c38076c56c04720c20d27bf6a9f4f4c6e0479a`. Newer local or remote work may exist. Reconcile it in the appropriate proof worktree without a reset, clean, or blind pull.

## Account for the 12G in `Lean/`

At proof revision `d4c38076`, the 3,003 tracked files under `Lean/` total 19,671,108 bytes of Git content. This can be reproduced with `git ls-tree -rl d4c38076 -- Lean | awk '$2 == "blob" {n++; b += $4} END {print n, b}'`. The reported 12G needs a local breakdown. From the worktree where it was observed, measure available space and identify the largest directories before making a new build tree or downloading a cache.

```bash
df -h -- Lean
du -xh --max-depth=3 -- Lean | sort -hr | head -n 25
```

The manifest pins 16 dependencies, including mathlib. The [WSL setup script](../scripts/setup-wsl.sh) runs `lake exe cache get`, and the [edition replay](../scripts/verify-edition-wsl.sh) starts in a new worktree. Lake normally keeps compiled project files in `Lean/.lake/build/` and dependency checkouts and their build products in `Lean/.lake/packages/`. If a cache is a symlink, inspect its target with `realpath` and run `du` and `df` on the target. If the largest directory is unexpected, identify its largest files and determine which command produced them. Check other replay worktrees for separate copies before estimating total disk use; account for shared files and links when estimating reclaimable space.

Keep source recovery small by copying changes and evidence. Leave installed packages and build caches in place while establishing what consumed the space. If free space is low, also check the Windows volume containing Debian’s virtual disk. Report any proposed cleanup by exact path and recoverable size before deleting anything. [Lake workspace layout](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/) · [WSL disk space](https://learn.microsoft.com/en-us/windows/wsl/disk-space)

## Verify the limit before running Lean

Use the same launcher for every worker. From the repository root, make a temporary copy from the fetched revision so that even an older, dirty worktree can use it. Run as the Debian user who owns the checkout.

```bash
launcher_dir=$(mktemp -d)
runner="$launcher_dir/run-kleene-limited.sh"
git show origin/main:scripts/run-kleene-limited.sh > "$runner" &&
  bash "$runner" /usr/bin/true
```

The probe must exit zero and print its cgroup path, a positive numeric `memory.max` at most 6000000000, and `memory.swap.max=0`. The launcher repeats the check inside the actual build before starting its command. It sets a 5 GB reclaim threshold, rounds the hard limit down to a whole page, sets `LEAN_NUM_THREADS=1`, and admits only one Kleene run per user across worktrees. Lake, Lean, the kernel checker and their child processes share the budget. The limit applies to memory charged to the build’s cgroup. Linux permits a brief overshoot while reclaiming memory. [Kernel cgroup v2 documentation](https://www.kernel.org/doc/html/latest/admin-guide/cgroup-v2.html#memory-interface-files)

If the user manager cannot start the scope or enforce the limit, repeat the probe with `bash "$runner" --system /usr/bin/true` from the ordinary Debian account. This uses sudo to create the scope and restores the caller’s UID and GID before the command runs. Use the same successful mode for subsequent commands.

If both probes fail, preserve the error and continue recovery and independent work. Check `ps -p 1 -o comm=` and `cat /sys/fs/cgroup/cgroup.controllers`. If Debian uses WSL init and systemd must be enabled, preserve the existing entries in `/etc/wsl.conf`, set `systemd=true` in its `[boot]` section and coordinate the required WSL restart with the active sessions. Repeat the probe before retrying Kleene. [systemd resource controls](https://www.freedesktop.org/software/systemd/man/latest/systemd.resource-control.html) · [systemd on WSL](https://learn.microsoft.com/en-us/windows/wsl/systemd)

## Resume the proof

From the recovered worktree’s `Lean/` directory, put the launcher in front of the exact focused command. The [Lake configuration](../Lean/lakefile.toml) already supplies `--memory=4096` to package builds. For a single source file, set `source_file` to its recovered path relative to `Lean/`, then use `bash "$runner" lake env lean -j1 --memory=4096 -DwarningAsError=true "$source_file"`. Insert `--system` immediately after `"$runner"` if the system probe was used. Run one target at a time. Keep the editor’s Lean server off that file while diagnosing it. Apply the same wrapper to each later build or replay that includes the reduction. Keep the coordinating Codex session outside the scope.

Save the combined output and the launcher’s exit status. If using `tee` in Bash, capture `${PIPESTATUS[0]}` immediately. Record the worktree, SHA, any uncommitted source digest, exact command, checked declaration, memory peak and OOM counters when available. If the kernel also terminates the logging shell, consult the unit journal for that boot. An exit status of 137 alone does not identify the cause.

If a focused attempt exhausts the budget, isolate the first expensive coordinate or subterm. Prove and check its projection equations separately, then rewrite the target with those lemmas. Keep large computation codes symbolic where the printed proof uses their defining equations. Retry after changing the proof or narrowing the diagnostic. Keep the 6 GB limit throughout. Preserve the PA quantifiers, program-index translation and output agreement required by the printed statement. Compare the recovered obligation with the [Kleene development record](reviews/V197_WSL2_DEVELOPMENT/NATIVE_KLEENE_COMPUTATIONS.md).

Record any remaining obstruction at its exact type and continue independent obligations. Resume the [v197 formalization instructions](CEI_V197_WSL2_FORMALIZATION_PROMPT.md) for integration, the serial full replay and the two independent audits on the same candidate. Preserve intermediate reports as evidence of the revision each actually examined.
