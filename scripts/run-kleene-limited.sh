#!/usr/bin/env bash
# Run one CEI Kleene build at a time, in a cgroup capped at six decimal GB.
set -euo pipefail

limit=6000000000
unit=cei-kleene-v197.scope

refuse() {
  printf 'Kleene build was not started: %s\n' "$*" >&2
  exit 125
}

if [[ ${1-} == --in-scope ]]; then
  shift
  (( $# )) || refuse 'missing command'
  relative=$(sed -n 's/^0:://p' /proc/self/cgroup)
  [[ $relative == /* && -f /sys/fs/cgroup/cgroup.controllers ]] ||
    refuse 'cannot locate this process in cgroup v2'
  group=/sys/fs/cgroup${relative%/}
  grep -Fxq -- "$$" "$group/cgroup.procs" ||
    refuse "cannot confirm this process belongs to $group"
  [[ -r $group/memory.max && -r $group/memory.swap.max ]] ||
    refuse "memory or swap controller unavailable in $group"
  hard=$(<"$group/memory.max")
  swap=$(<"$group/memory.swap.max")
  [[ $hard =~ ^[0-9]+$ && $swap == 0 ]] && (( hard > 0 && hard <= limit )) ||
    refuse "read back memory.max=$hard memory.swap.max=$swap in $group"

  # User and system scopes share this lock, including across project worktrees.
  mkdir -p -- "$HOME/.cache/cei"
  exec 9>>"$HOME/.cache/cei/kleene-v197.lock"
  flock -n 9 || refuse 'another Kleene run already holds the lock'
  export LEAN_NUM_THREADS=1
  printf 'cgroup=%s memory.max=%s memory.swap.max=%s LEAN_NUM_THREADS=1\n' \
    "$group" "$hard" "$swap" >&2
  printf 'command:' >&2
  printf ' %q' "$@" >&2
  printf '\n' >&2

  status=0
  "$@" || status=$?
  if [[ -r $group/memory.peak ]]; then
    printf 'memory.peak=%s\n' "$(<"$group/memory.peak")" >&2
  fi
  if [[ -r $group/memory.swap.current ]]; then
    printf 'memory.swap.current=%s\n' "$(<"$group/memory.swap.current")" >&2
  fi
  if [[ -r $group/memory.swap.peak ]]; then
    printf 'memory.swap.peak=%s\n' "$(<"$group/memory.swap.peak")" >&2
  fi
  if [[ -r $group/memory.events ]]; then
    printf 'memory.events\n' >&2
    cat "$group/memory.events" >&2
  fi
  printf 'command exit=%d\n' "$status" >&2
  exit "$status"
fi

manager=user
if [[ ${1-} == --system ]]; then
  manager=system
  shift
fi
if (( $# == 0 )); then
  printf 'Usage: %s [--system] COMMAND [ARG ...]\n' "$0" >&2
  exit 2
fi

page=$(getconf PAGESIZE)
hard=$((limit / page * page))
scope=(--scope --collect --unit="$unit" --property=MemoryAccounting=yes
       --property=MemoryHigh=5000000000 --property="MemoryMax=$hard"
       --property=MemorySwapMax=0)
run_help=$(systemd-run --help)
if [[ $run_help == *--expand-environment=* ]]; then
  scope+=(--expand-environment=no)
fi
self=$(realpath -- "${BASH_SOURCE[0]}")
if [[ $manager == user ]]; then
  exec systemd-run --user "${scope[@]}" -- /bin/bash "$self" --in-scope "$@"
fi

# Only scope creation uses sudo. Drop privileges before reading the user-owned
# script or starting a project command. Restore the caller's toolchain path.
account_env=(/usr/bin/env --chdir="$PWD" "PATH=$PATH")
for name in ELAN_HOME SSH_AUTH_SOCK; do
  if [[ -v $name ]]; then account_env+=("$name=${!name}"); fi
done
exec sudo -- /usr/bin/systemd-run "${scope[@]}" -- \
  /usr/bin/setpriv --reuid="$(id -u)" --regid="$(id -g)" --init-groups --reset-env -- \
  "${account_env[@]}" /bin/bash "$self" --in-scope "$@"
