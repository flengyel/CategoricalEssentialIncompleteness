#!/usr/bin/env bash
# Replay the current edition or an explicitly pinned revision in a detached worktree.
set -euo pipefail
repo=$(git rev-parse --show-toplevel)
git -C "$repo" fetch origin
if (($# == 0)); then
  # A report may be published after the last change to the audited sources.
  revision=$(git -C "$repo" log -1 --format=%H origin/main -- \
    AGENTS.md Lean scripts MANUSCRIPT_CURRENT.json MANUSCRIPT_SOURCE.json \
    SOURCE_PINS.json LOCAL_PATCHES.json 'FORMALIZATION_STATUS_V*.md' \
    manuscript/latex 'manuscript/*.pdf' 'manuscript/*.zip')
elif (($# == 1)) && [[ $1 =~ ^[0-9a-f]{40}$ ]]; then
  revision=$1
else
  echo 'Usage: bash scripts/verify-edition-wsl.sh [40-character candidate commit]' >&2
  exit 2
fi
git -C "$repo" merge-base --is-ancestor "$revision" origin/main
parent=$(dirname "$repo")
checkout=$(mktemp -d "$parent/CEI-verify-${revision:0:12}-XXXXXX")
git -C "$repo" worktree add --detach "$checkout" "$revision"
cd "$checkout"
[[ $(git rev-parse HEAD) == "$revision" ]]
[[ -z $(git status --porcelain=v1) ]]
printf 'Tested commit %s\nVerification worktree %s\n' "$revision" "$checkout"
python3 scripts/verify.py --manuscript-only
python3 - <<'PY'
import json
from pathlib import Path

manifest = json.loads(Path('MANUSCRIPT_CURRENT.json').read_text())
records = {row['path']: row for row in manifest['files']}
print(f"Manuscript v{manifest['version']}")
for key in ('pdf', 'source_archive'):
    if key in manifest:
        path = manifest[key]
        print(records[path]['sha256'], path)
PY
exec bash scripts/setup-wsl.sh
