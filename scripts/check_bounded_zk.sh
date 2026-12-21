#!/bin/sh
# Verify an owned-resource transfer using fresh processes for proving and checking.
set -eu
repo=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)
case $# in
  0) setup= ;;
  1) setup=$(CDPATH='' cd -- "$1" && pwd)
     if [ ! -s "$setup/params.bin" ] || [ ! -s "$setup/vk.bin" ]; then
       echo "Expected params.bin and vk.bin in $setup" >&2
       exit 1
     fi ;;
  *) echo "Usage: $0 [existing-setup-directory]" >&2; exit 2 ;;
esac

scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' 0
trap 'exit 1' HUP INT TERM
crate="$repo/runtime/vertra-zk"
build_dir=${CARGO_TARGET_DIR:-"$crate/target"}
cargo build --locked --release --manifest-path "$crate/Cargo.toml" --target-dir "$build_dir"
zk=$(CDPATH='' cd -- "$build_dir/release" && pwd)/vertra-zk
cargo build --locked --manifest-path "$repo/runtime/hcp-wallet/Cargo.toml" --target-dir "$scratch/wallet-build"
wallet="$scratch/wallet-build/debug/hcp-wallet"
(cd "$repo/lean" && lake build Protocol.Transfer.Owned.BoundedProof)
entry() (
  cd "$repo/lean"
  lake env lean --run ../runtime/vertra-zk/Run.lean "$@"
)
reject() {
  if "$@"; then
    echo "Unexpected acceptance: $*" >&2
    exit 1
  fi
}

if [ -z "$setup" ]; then
  setup="$scratch/setup"
  "$zk" setup "$setup"
fi
vk="$setup/vk.bin"
first="$scratch/first"
other="$scratch/other"
proof="$scratch/proof.bin"
entry prepare "$vk" "$first" 1
entry prepare "$vk" "$other" 2
cmp "$first/instance.bin" "$other/instance.bin"
cmp "$first/witness.bin" "$other/witness.bin"
if cmp -s "$first/public.bin" "$other/public.bin"; then
  echo "Changing the output left the full signing input unchanged." >&2
  exit 1
fi

"$zk" prove "$setup/params.bin" "$first/witness.bin" "$first/public.bin" "$proof"
"$zk" verify "$vk" "$first/public.bin" "$proof"
# The normal ledger entry point also checks a repeat spend against its successor.
entry verify "$zk" "$vk" "$proof" 1
reject "$zk" verify "$vk" "$other/public.bin" "$proof"
reject entry verify "$zk" "$vk" "$proof" 2

python3 - "$first/public.bin" "$proof" "$scratch" <<'PY'
from pathlib import Path
import sys

public_file, proof_file, directory = map(Path, sys.argv[1:])
public = public_file.read_bytes()
owner_role = b"HOMOTOPICAL_ENCRYPT_OWNER_INTENT_V1"
assert public.count(owner_role) == 1
(directory / "wrong-role.bin").write_bytes(public.replace(owner_role, b"HOMOTOPICAL_ENCRYPT_RELAY_INTENT_V1"))
proof = proof_file.read_bytes()
domain = b"VERTRA_NATIVE_OWNER_GROTH16_BLS12_381_V1"
assert proof.startswith(domain)
changed = bytearray(proof)
changed[len(domain)] ^= 1  # Change the public tag while preserving the encoded curve points.
(directory / "changed-tag.bin").write_bytes(changed)
(directory / "trailing.bin").write_bytes(proof + b"\x00")
PY
reject "$zk" verify "$vk" "$scratch/wrong-role.bin" "$proof"
reject "$zk" verify "$vk" "$first/public.bin" "$scratch/changed-tag.bin"
reject "$zk" verify "$vk" "$first/public.bin" "$scratch/trailing.bin"

# A second native opening uses the same circuit and verification key. Paper 1's
# sampler constructs its ciphertext independently from the prover's witness.
direct="$scratch/direct"
wallet_proof="$scratch/wallet-proof.bin"
entry prepare-wallet "$vk" "$direct" 1
"$wallet" check 1 "$direct/ciphertext.bin"
reject "$wallet" check 1 "$first/ciphertext.bin"
"$zk" prove "$setup/params.bin" "$direct/witness.bin" "$direct/public.bin" "$wallet_proof"
entry verify-wallet "$zk" "$vk" "$wallet_proof" 1
reject "$zk" verify "$vk" "$first/public.bin" "$wallet_proof"
reject "$zk" verify "$vk" "$direct/public.bin" "$proof"
printf '1\n' > "$scratch/teaching-key.bits"
printf '1\n' > "$scratch/expected-message.bits"
"$wallet" open "$scratch/teaching-key.bits" "$direct/ciphertext.bin" > "$scratch/recovered.bits"
cmp "$scratch/expected-message.bits" "$scratch/recovered.bits"
echo "Verified both bounded transfers, intent and ciphertext binding, replay, and one-bit wallet recovery."
