#!/usr/bin/env bash
# Shared setup for the clean Linux runners. Invoke from formal/.
set -euo pipefail
(
  cd "$RUNNER_TEMP"
  curl --fail --silent --show-error --location --retry 3 \
    https://github.com/leanprover/elan/releases/download/v4.5.0/elan-x86_64-unknown-linux-gnu.tar.gz \
    --output elan.tar.gz
  echo "797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4  elan.tar.gz" | sha256sum --check
  tar -xzf elan.tar.gz elan-init
  ./elan-init -y --default-toolchain none --no-modify-path
)
echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
export PATH="$HOME/.elan/bin:$PATH"
lean --version
mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' *.lean twelve/*.lean | sort -u)
(( ${#modules[@]} > 0 ))
lake exe cache get "${modules[@]}"
test -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Finset/Card.olean
