#!/bin/sh
# Exercise a fresh process for each ledger operation, as a recipient would.
set -eu
repo=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)
cd "$repo/lean"
lake build Protocol.Storage.PublicStack.LocalChain Protocol.Ledger.StateCodec Protocol.Transfer.PathSignature.NativeSignSampler.CheckedRecovery
wallet_dir="$repo/runtime/hcp-wallet"
lake env lean "$wallet_dir/tests/ArchivedProfile.lean"
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
cargo build --locked --manifest-path "$wallet_dir/Cargo.toml" --target-dir "$scratch/build"
wallet="$scratch/build/debug/hcp-wallet"
chain() { lake env lean --run Protocol/Storage/PublicStack/LocalChain.lean "$@"; }
expect_rejection() {
  if chain "$@"; then
    echo "Unexpected success from $1." >&2
    exit 1
  fi
}

printf '101\n' > "$scratch/first.bits"
printf '10\n' > "$scratch/second.bits"
"$wallet" seal "$scratch/first.bits" "$scratch/first"
"$wallet" seal "$scratch/second.bits" "$scratch/second"
lake env lean --run "$wallet_dir/tests/Reference.lean" "$scratch/first/key.bits" \
  "$scratch/first.bits" "$scratch/first/ciphertext.hcp"

store="$scratch/store"
genesis=$(chain init "$store")
chain read-bucket "$store" "$genesis" "$scratch/genesis.bucket"
test -s "$scratch/genesis.bucket"
expect_rejection select-bucket "$scratch/genesis.bucket" "$genesis" 0 "$scratch/genesis.hcp"
test ! -e "$scratch/genesis.hcp"
# A V1 writer archived this one-bit all-zero cochain under the generic grammar.
# The pinned bundle exercises compatibility without enabling legacy writes.
legacy_pin=92ccaf242930accc9e9fa9f9e05ad3eaa6a1ccb6f40a50a78cd91fa6ab25f17a
gzip -dc "$repo/scripts/fixtures/local-chain-v1-zero.bucket.gz" > "$scratch/legacy.bucket"
legacy="$scratch/legacy"
test "$(chain init "$legacy")" = "$genesis"
test "$(chain sync-bucket "$legacy" "$genesis" "$scratch/legacy.bucket" "$legacy_pin")" = "$legacy_pin"
legacy_digest=$(chain get "$legacy" "$legacy_pin" 1 "$scratch/legacy.hcp")
test "$legacy_digest" = 9378bd6f31dbc714290192f01597c9dcb8958dcef7ec939920702c691573b76a
chain get-ciphertext "$legacy" "$legacy_digest" "$scratch/legacy-by-hash.hcp"
cmp "$scratch/legacy.hcp" "$scratch/legacy-by-hash.hcp"
if "$wallet" check 1 "$scratch/legacy.hcp"; then exit 1; fi
expect_rejection append "$store" "$genesis" 0 1 "$scratch/legacy.hcp"
mixed=$(chain append "$legacy" "$legacy_pin" 1 2 "$scratch/second/ciphertext.hcp")
chain get "$legacy" "$mixed" 1 "$scratch/legacy-after-upgrade.hcp"
cmp "$scratch/legacy.hcp" "$scratch/legacy-after-upgrade.hcp"

first=$(chain append "$store" "$genesis" 0 1 "$scratch/first/ciphertext.hcp")
# Prepare once at this parent. Changing the recipient or the content address
# must fail even when the replacement is a valid wallet object of the same width.
owner="$scratch/second.owner"
chain prepare-owner "$store" "$first" 1 2 "$scratch/second/ciphertext.hcp" "$owner"
python3 - "$scratch/second/ciphertext.hcp" "$scratch/alternate.hcp" <<'PYCODE'
from pathlib import Path
import sys
original, alternate = map(Path, sys.argv[1:])
data = bytearray(original.read_bytes())
data[-4] ^= 1
alternate.write_bytes(data)
PYCODE
"$wallet" check 2 "$scratch/alternate.hcp"
expect_rejection append-authorized "$store" "$first" 1 3 "$scratch/second/ciphertext.hcp" "$owner" 3 1
expect_rejection append-authorized "$store" "$first" 1 2 "$scratch/alternate.hcp" "$owner" 3 1
second=$(chain append-authorized "$store" "$first" 1 2 "$scratch/second/ciphertext.hcp" "$owner" 3 1)
expect_rejection append-authorized "$store" "$second" 1 2 "$scratch/second/ciphertext.hcp" "$owner" 4 1
if chain append "$store" "$first" 1 3 "$scratch/second/ciphertext.hcp"; then
  echo "A stale parent was accepted." >&2
  exit 1
fi
status=$(chain status "$store" "$second")
printf '%s\n' "$status"
printf '%s\n' "$status" | grep -Fx 'height 2'
digest=$(chain get "$store" "$second" 1 "$scratch/retrieved.hcp")
test "$(chain resolve-ciphertext "$store" "$second" 1)" = "$digest"
chain get-ciphertext "$store" "$digest" "$scratch/by-hash.hcp"
cmp "$scratch/first/ciphertext.hcp" "$scratch/by-hash.hcp"
"$wallet" check 3 "$scratch/by-hash.hcp"
expect_rejection get-ciphertext "$store" "$second" "$scratch/not-ciphertext.hcp"
expect_rejection get-ciphertext "$store" '../public-history' "$scratch/not-ciphertext.hcp"
test ! -e "$scratch/not-ciphertext.hcp"
damaged_store="$scratch/damaged-store"
mkdir -p "$damaged_store/objects"
cp "$scratch/alternate.hcp" "$damaged_store/objects/$digest"
expect_rejection get-ciphertext "$damaged_store" "$digest" "$scratch/not-ciphertext.hcp"
test ! -e "$scratch/not-ciphertext.hcp"
cmp "$scratch/first/ciphertext.hcp" "$scratch/retrieved.hcp"
"$wallet" open "$scratch/first/key.bits" "$scratch/retrieved.hcp" > "$scratch/opened.bits"
cmp "$scratch/first.bits" "$scratch/opened.bits"
echo "Recovered the original message from the archived first transfer after two appends."

first_reader="$scratch/first.bucket"
second_reader="$scratch/second.bucket"
# Both readers make the same public request. A retry returns the same complete bytes.
chain read-bucket "$store" "$second" "$first_reader"
chain read-bucket "$store" "$second" "$second_reader"
cmp "$first_reader" "$second_reader"
expect_rejection read-bucket "$store" "$first" "$scratch/stale.bucket"
test ! -e "$scratch/stale.bucket"
printf 'preserve\n' > "$scratch/existing"
expect_rejection read-bucket "$store" "$second" "$scratch/existing"
printf 'preserve\n' | cmp - "$scratch/existing"

# The source is offline before the response enters the relay path.
mv "$store" "$scratch/offline-store"

lake build Protocol.Routing.LocalRelay
cargo build --locked --manifest-path "$repo/runtime/hcp-relay-keys/Cargo.toml" --target-dir "$scratch/build"
HCP_RELAY_KEYS="$scratch/build/debug/hcp-relay-keys"
export HCP_RELAY_KEYS
relay() { lake env lean --run Protocol/Routing/LocalRelay.lean "$@"; }
for node in a b c; do
  "$HCP_RELAY_KEYS" keygen "$scratch/$node.key" "$scratch/$node.pub"
done

a="$scratch/a.pub"
b="$scratch/b.pub"
c="$scratch/c.pub"
route="$scratch/approved.route"
relay advertise demo 9 "$a" "$scratch/a.key" - - "$b" ab "$scratch/a.ad"
relay advertise demo 9 "$b" "$scratch/b.key" "$a" ab "$c" bc "$scratch/b.ad"
relay advertise demo 9 "$c" "$scratch/c.key" "$b" bc - - "$scratch/c.ad"
route_pin=$(relay plan demo 9 "$route" "$a" "$scratch/a.ad" "$b" "$scratch/b.ad" "$c" "$scratch/c.ad")
if relay plan demo 10 "$scratch/stale.route" "$a" "$scratch/a.ad" "$b" "$scratch/b.ad" "$c" "$scratch/c.ad"; then
  echo "The route planner accepted advertisements from an earlier epoch." >&2
  exit 1
fi
test ! -e "$scratch/stale.route"

# Capture the first signed handoff for rejection checks. Only the first process
# receives the source bucket. The two downstream hops consume their predecessor's output.
relay hop "$route" "$route_pin" 0 "$a" "$scratch/a.key" < "$first_reader" |
  tee "$scratch/a-to-b.packet" |
  relay hop "$route" "$route_pin" 1 "$b" "$scratch/b.key" |
  relay hop "$route" "$route_pin" 2 "$c" - > "$scratch/delivered.bucket"
cmp "$first_reader" "$scratch/delivered.bucket"

if relay hop "$route" "$route_pin" 2 "$c" - < "$scratch/a-to-b.packet" > "$scratch/skipped.bucket"; then
  echo "The recipient accepted a packet that skipped its predecessor." >&2
  exit 1
fi
test ! -s "$scratch/skipped.bucket"

python3 - "$scratch/a-to-b.packet" "$first_reader" "$scratch/altered.packet" <<'PY'
from pathlib import Path
import sys

wire, source, altered = map(Path, sys.argv[1:])
packet = bytearray(wire.read_bytes())
bucket = source.read_bytes()
assert bucket and packet.endswith(bucket)
packet[-1] ^= 1
altered.write_bytes(packet)
PY
if relay hop "$route" "$route_pin" 1 "$b" "$scratch/b.key" < "$scratch/altered.packet" > "$scratch/rejected.packet"; then
  echo "The middle relay forwarded a payload changed after signing." >&2
  exit 1
fi
test ! -s "$scratch/rejected.packet"

chain select-bucket "$scratch/delivered.bucket" "$second" 1 "$scratch/selected-first.hcp"
chain select-bucket "$second_reader" "$second" 2 "$scratch/selected-second.hcp"
cmp "$scratch/first/ciphertext.hcp" "$scratch/selected-first.hcp"
cmp "$scratch/second/ciphertext.hcp" "$scratch/selected-second.hcp"
"$wallet" open "$scratch/second/key.bits" "$scratch/selected-second.hcp" > "$scratch/selected.bits"
cmp "$scratch/second.bits" "$scratch/selected.bits"

expect_rejection select-bucket "$first_reader" "$first" 1 "$scratch/wrong-pin.hcp"
test ! -e "$scratch/wrong-pin.hcp"
expect_rejection select-bucket "$first_reader" "$second" 99 "$scratch/absent.hcp"
test ! -e "$scratch/absent.hcp"
expect_rejection select-bucket "$first_reader" "$second" 2 "$scratch/selected-first.hcp"
cmp "$scratch/first/ciphertext.hcp" "$scratch/selected-first.hcp"

# Alter the last parity sign of a later, unselected cell. Both signs are valid wallet ciphertexts.
python3 - "$first_reader" "$scratch/second/ciphertext.hcp" "$scratch" <<'PY'
from pathlib import Path
import sys

source, ciphertext, scratch = map(Path, sys.argv[1:])
bundle = bytearray(source.read_bytes())
(scratch / "truncated.bucket").write_bytes(bundle[:-1])
(scratch / "trailing.bucket").write_bytes(bundle + b"\x00")
record = ciphertext.read_bytes()
offset = bundle.index(record)
assert record[-4:] in (bytes([0, 1, 2, 0]), bytes([1, 1, 2, 0]))
bundle[offset + len(record) - 4] ^= 1
(scratch / "damaged.bucket").write_bytes(bundle)
PY
for kind in damaged truncated trailing; do
  expect_rejection select-bucket "$scratch/$kind.bucket" "$second" 1 "$scratch/$kind.hcp"
  test ! -e "$scratch/$kind.hcp"
done
echo "Verified both private selections offline and rejected damage to an unselected cell."

"$wallet" open "$scratch/first/key.bits" "$scratch/selected-first.hcp" > "$scratch/routed.bits"
cmp "$scratch/first.bits" "$scratch/routed.bits"
if relay hop "$route" "$second" 1 "$b" "$scratch/b.key" < "$scratch/a-to-b.packet" > "$scratch/wrong-route.packet"; then
  echo "The middle relay accepted a history pin in place of the approved route pin." >&2
  exit 1
fi
test ! -s "$scratch/wrong-route.packet"
echo "Recovered the original wallet plaintext through two signed process handoffs."

# A signs the same first hop on A→B and A→B→C. Its packet on the longer
# route must fail on the shorter route even at the same recipient and edge index.
short_route="$scratch/short.route"
relay advertise demo 9 "$b" "$scratch/b.key" "$a" ab - - "$scratch/b-final.ad"
short_pin=$(relay plan demo 9 "$short_route" "$a" "$scratch/a.ad" "$b" "$scratch/b-final.ad")
test "$short_pin" != "$route_pin"
if relay hop "$short_route" "$short_pin" 1 "$b" - < "$scratch/a-to-b.packet" > "$scratch/cross-route.bucket"; then
  echo "The recipient accepted a packet from a different approved route." >&2
  exit 1
fi
test ! -s "$scratch/cross-route.bucket"
echo "Rejected the signed first-hop packet on a different route with the same first handoff."

# Build a second valid height-two history sharing the first transfer.
fork="$scratch/fork"
test "$(chain init "$fork")" = "$genesis"
test "$(chain append "$fork" "$genesis" 0 1 "$scratch/first/ciphertext.hcp")" = "$first"
chain read-bucket "$fork" "$first" "$scratch/prefix.bucket"
fork_pin=$(chain append "$fork" "$first" 1 3 "$scratch/second/ciphertext.hcp")
test "$fork_pin" != "$second"
chain read-bucket "$fork" "$fork_pin" "$scratch/fork.bucket"

replica="$scratch/replica"
test "$(chain init "$replica")" = "$genesis"
test "$(chain sync-bucket "$replica" "$genesis" "$scratch/prefix.bucket" "$first")" = "$first"
reject_sync() {
  cp "$replica/public-history" "$scratch/before-sync.pin"
  expect_rejection sync-bucket "$replica" "$@"
  cmp "$scratch/before-sync.pin" "$replica/public-history"
}

# Duplicate the first transfer and its exact stack objects. The new index
# commits both occurrences. Its hashes and prefix pass, but replay spends 0 twice.
replay_pin=$(python3 - "$scratch/prefix.bucket" "$scratch/replay.bucket" "$first" <<'PY'
from hashlib import sha256
from pathlib import Path
import sys

source, output, expected_pin = sys.argv[1:]
data = Path(source).read_bytes()
bucket_tag = b"HODGE_HISTORY_BUCKET_V1"
index_tag = b"HODGE_PUBLIC_STACK_HISTORY_V1"
assert data.startswith(bucket_tag)
start = len(bucket_tag) + 8
end = start + int.from_bytes(data[len(bucket_tag):start], "little")
index = data[start:end]
assert sha256(index).hexdigest() == expected_pin
# A one-digit natural is encoded as tag, digit, terminator.
assert index.startswith(index_tag + bytes([1, 1, 0]))
root_field = index[len(index_tag) + 3:]
duplicate_index = index_tag + bytes([1, 2, 0]) + root_field * 2
stack = data[end:]
assert stack
Path(output).write_bytes(
    bucket_tag + len(duplicate_index).to_bytes(8, "little") + duplicate_index + stack * 2
)
print(sha256(duplicate_index).hexdigest())
PY
)
reject_sync "$first" "$scratch/replay.bucket" "$replay_pin" > "$scratch/replay.log" 2>&1
if ! grep -F "Archived transfer failed ciphertext profile or ordered replay checks." "$scratch/replay.log"; then
  cat "$scratch/replay.log" >&2
  exit 1
fi

delivered="$scratch/delivered.bucket"
test "$(chain sync-bucket "$replica" "$first" "$delivered" "$second")" = "$second"
test "$(chain sync-bucket "$replica" "$second" "$delivered" "$second")" = "$second"
reject_sync "$first" "$delivered" "$second"
reject_sync "$second" "$scratch/prefix.bucket" "$first"
reject_sync "$second" "$scratch/fork.bucket" "$fork_pin"
reject_sync "$second" "$scratch/damaged.bucket" "$second"
reject_sync "$second" "$delivered" "$fork_pin"

# Each operation reopens the replica in a fresh process after the failed syncs.
chain read-bucket "$replica" "$second" "$scratch/reexported.bucket"
cmp "$delivered" "$scratch/reexported.bucket"
chain get "$replica" "$second" 2 "$scratch/replica.hcp"
cmp "$scratch/replica.hcp" "$scratch/second/ciphertext.hcp"
"$wallet" open "$scratch/second/key.bits" "$scratch/replica.hcp" > "$scratch/replica.bits"
cmp "$scratch/replica.bits" "$scratch/second.bits"
third=$(chain append "$replica" "$second" 2 3 "$scratch/first/ciphertext.hcp")
chain status "$replica" "$third" > "$scratch/continued.status"
grep -Fx 'height 3' "$scratch/continued.status"
grep -Fx 'live resource IDs [3]' "$scratch/continued.status"
echo "Synchronized and extended the receiver's ledger after validating the complete routed bucket."
