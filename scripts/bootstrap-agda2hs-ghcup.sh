#!/usr/bin/env bash
set -euo pipefail

# Install the newest GHCup-supported GHC with the newest stable Agda2HS
# dependency-compatible Agda release.
ghcup install ghc 9.14.1
ghcup set ghc 9.14.1
ghcup install cabal latest
ghcup set cabal latest

cabal update
tool_source="$(mktemp -d)"
trap 'rm -rf "$tool_source"' EXIT
git clone --depth 1 --branch v1.5 https://github.com/agda/agda2hs.git "$tool_source/agda2hs"
test "$(git -C "$tool_source/agda2hs" rev-parse HEAD)" = "c6e41fd08121bb38239fa9c61ccfbd7c7b8f17d3"
(
  cd "$tool_source/agda2hs"
  cabal install --jobs=2 --installdir="$HOME/.cabal/bin" Agda-2.9.0 .
)
export PATH="$HOME/.cabal/bin:$PATH"

mkdir -p "$HOME/.agda"
base_lib_file="$(agda2hs locate)"
grep -qxF "$base_lib_file" "$HOME/.agda/libraries" 2>/dev/null || \
  printf '%s\n' "$base_lib_file" >> "$HOME/.agda/libraries"
grep -qxF agda2hs-base "$HOME/.agda/defaults" 2>/dev/null || \
  printf '%s\n' agda2hs-base >> "$HOME/.agda/defaults"

agda --setup
