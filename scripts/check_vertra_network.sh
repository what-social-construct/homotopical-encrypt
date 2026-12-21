#!/bin/sh
set -eu
repo=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)
cd "$repo/lean"
lake build Protocol.Storage.PublicStack.LocalChain Protocol.Routing.LocalRelay
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
for tool in hcp-wallet hcp-relay-keys; do
  cargo build --locked --manifest-path "$repo/runtime/$tool/Cargo.toml" --target-dir "$scratch/build"
done
export HCP_RELAY_KEYS="$scratch/build/debug/hcp-relay-keys"
lake env python3 "$repo/runtime/vertra-network/check.py" "$scratch/build/debug/hcp-wallet"
