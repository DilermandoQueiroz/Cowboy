#!/usr/bin/env bash
# Translates the core's `blade_sign` to Lean again and compares the result with the committed file.
# Needs charon and aeneas on PATH, see README.md. With --update, replaces the committed file.
set -euo pipefail
formal="$(cd "$(dirname "$0")" && pwd)"
committed="$formal/CowboyRust/CowboyCore.lean"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

cd "$formal/../crates/cowboy-core"
CARGO_TARGET_DIR="$tmp/target" charon cargo --preset=aeneas --sysroot default \
  --start-from cowboy_core::blade_sign::blade_sign --dest-file "$tmp/cowboy_core.llbc"
aeneas -backend lean "$tmp/cowboy_core.llbc" -dest "$tmp"

if [ "${1:-}" = --update ]; then
  cp "$tmp/CowboyCore.lean" "$committed"
fi
if ! diff -u "$committed" "$tmp/CowboyCore.lean"; then
  echo "The translation is stale. Run formal/check-translation.sh --update, then check the proofs." >&2
  exit 1
fi
echo "The translation is up to date."
