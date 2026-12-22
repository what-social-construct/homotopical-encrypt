#!/bin/sh
# Local series validation, or the weighted certificate and loopback replay.
set -eu
repo=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)
profile=weighted
if [ "${1-}" = --series ]; then
  profile=series
  shift
fi
case $# in
  0) ;;
  1) set -- "$(CDPATH='' cd -- "$1" && pwd)" ;;
  *) echo "Usage: $0 [--series] [existing-development-setup]" >&2; exit 2 ;;
esac
for tool in hcp-relay-keys hcp-wallet; do
  if [ "$profile" = series ] && [ "$tool" = hcp-wallet ]; then continue; fi
  cargo build --locked --manifest-path "$repo/runtime/$tool/Cargo.toml" --target-dir "$repo/runtime/$tool/target"
done
cargo build --locked --release --manifest-path "$repo/runtime/vertra-zk/Cargo.toml" --target-dir "$repo/runtime/vertra-zk/target"
export VERTRA_KEYS="$repo/runtime/hcp-relay-keys/target/debug/hcp-relay-keys"
export HCP_RELAY_KEYS="$VERTRA_KEYS"
export VERTRA_ZK="$repo/runtime/vertra-zk/target/release/vertra-zk"
python3 -B "$repo/runtime/vertra-validator/test_series.py"
cd "$repo/lean"
if [ "$profile" = series ]; then
  lake build Protocol.Storage.PublicStack.ValidatorChain
  exec lake env python3 -Bu ../runtime/vertra-validator/check_series.py "$@"
fi
lake build Protocol.Vertra Protocol.Storage.PublicStack.CertifiedChain \
  Protocol.Storage.PublicStack.LocalChain Protocol.Routing.LocalRelay
lake env python3 -u ../runtime/vertra-validator/check.py "$repo/runtime/hcp-wallet/target/debug/hcp-wallet" "$@"
