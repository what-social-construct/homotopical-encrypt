#!/bin/sh
# Exercise a fresh process for each ledger operation, as a recipient would.
set -eu
repo=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)
cd "$repo/lean"
lake build Protocol.Storage.PublicStack.LocalChain Protocol.Transfer.PathSignature.NativeSignSampler.CheckedRecovery
wallet_dir="$repo/runtime/hcp-wallet"
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
cargo build --locked --manifest-path "$wallet_dir/Cargo.toml" --target-dir "$scratch/build"
wallet="$scratch/build/debug/hcp-wallet"
chain() { lake env lean --run Protocol/Storage/PublicStack/LocalChain.lean "$@"; }

printf '101\n' > "$scratch/first.bits"
printf '10\n' > "$scratch/second.bits"
"$wallet" seal "$scratch/first.bits" "$scratch/first"
"$wallet" seal "$scratch/second.bits" "$scratch/second"
lake env lean --run "$wallet_dir/tests/Reference.lean" "$scratch/first/key.bits" \
  "$scratch/first.bits" "$scratch/first/ciphertext.hcp"

store="$scratch/store"
genesis=$(chain init "$store")
first=$(chain append "$store" "$genesis" 0 1 "$scratch/first/ciphertext.hcp")
second=$(chain append "$store" "$first" 1 2 "$scratch/second/ciphertext.hcp")
if chain append "$store" "$first" 1 3 "$scratch/second/ciphertext.hcp"; then
  echo "A stale parent was accepted." >&2
  exit 1
fi
status=$(chain status "$store" "$second")
printf '%s\n' "$status"
printf '%s\n' "$status" | grep -Fx 'height 2'
chain get "$store" "$second" 1 "$scratch/retrieved.hcp"
cmp "$scratch/first/ciphertext.hcp" "$scratch/retrieved.hcp"
"$wallet" open "$scratch/first/key.bits" "$scratch/retrieved.hcp" > "$scratch/opened.bits"
cmp "$scratch/first.bits" "$scratch/opened.bits"
echo "Recovered the original message from the archived first transfer after two appends."
