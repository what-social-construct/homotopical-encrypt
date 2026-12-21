#!/bin/sh
# One signed transfer through independent validators, restart and loopback recovery.
set -eu
repo=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)
case $# in
  0) ;;
  1) set -- "$(CDPATH='' cd -- "$1" && pwd)" ;;
  *) echo "Usage: $0 [existing-development-setup]" >&2; exit 2 ;;
esac
for tool in hcp-wallet hcp-relay-keys; do
  cargo build --locked --manifest-path "$repo/runtime/$tool/Cargo.toml" --target-dir "$repo/runtime/$tool/target"
done
cargo build --locked --release --manifest-path "$repo/runtime/vertra-zk/Cargo.toml" --target-dir "$repo/runtime/vertra-zk/target"
export VERTRA_KEYS="$repo/runtime/hcp-relay-keys/target/debug/hcp-relay-keys"
export HCP_RELAY_KEYS="$VERTRA_KEYS"
export VERTRA_ZK="$repo/runtime/vertra-zk/target/release/vertra-zk"
cd "$repo/lean"
lake build Protocol.Vertra Protocol.Storage.PublicStack.CertifiedChain \
  Protocol.Storage.PublicStack.LocalChain Protocol.Routing.LocalRelay
lake env python3 -u ../runtime/vertra-validator/check.py "$repo/runtime/hcp-wallet/target/debug/hcp-wallet" "$@"
