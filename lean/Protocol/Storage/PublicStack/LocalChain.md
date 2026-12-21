# Run a local chain

The local ledger starts with resource `0` worth seven units. Each accepted transfer spends one live resource and creates a fresh resource of equal value. New transfers accept the direct unit-sign wallet profile at a positive width. Canonical Paper 1 ciphertext bytes keep their existing wire format. The ledger archives the complete ciphertext, its cell directory, and the checked transfer packet under SHA-256 addresses.

This walkthrough uses the V1/V2 fixture verifier. For the same seven-unit
example with a bounded owner proof, a pinned four-key committee, detached
votes and independent replica replay, use the [certified-chain guide](../../../../runtime/vertra-validator/README.md)
and a separate store. Both readers share the object store and history format.
Each reader enforces its own verification policy.

From the repository's `lean/` directory, build once and define a shell command for the runner.

```sh
lake build Protocol.Storage.PublicStack.LocalChain
chain() { lake env lean --run Protocol/Storage/PublicStack/LocalChain.lean "$@"; }
```

Build the [Rust fresh-sign wallet](../../../../runtime/hcp-wallet/) and seal two example bit strings with independent keys. Keep the wallet directories private and pass only their ciphertext files to the ledger.

```sh
wallet_dir=../runtime/hcp-wallet
cargo build --manifest-path "$wallet_dir/Cargo.toml"
wallet="$wallet_dir/target/debug/hcp-wallet"
demo=$(mktemp -d)
printf '101' > "$demo/first.bits"
printf '10' > "$demo/second.bits"
"$wallet" seal "$demo/first.bits" "$demo/first"
"$wallet" seal "$demo/second.bits" "$demo/second"
```

Run the following in the same shell. Each ledger invocation starts a fresh process. Initialization and append print the new history pin on standard output. Keep that pin to check the next operation.

```sh
store="$demo/ledger"
genesis=$(chain init "$store")
first=$(chain append "$store" "$genesis" 0 1 "$demo/first/ciphertext.hcp")
"$wallet" check 2 "$demo/second/ciphertext.hcp"
chain prepare-owner "$store" "$first" 1 2 "$demo/second/ciphertext.hcp" "$demo/second.owner"
second=$(chain append-authorized "$store" "$first" 1 2 "$demo/second/ciphertext.hcp" "$demo/second.owner" 3 1)
chain status "$store" "$second"
digest=$(chain resolve-ciphertext "$store" "$second" 1)
chain get-ciphertext "$store" "$digest" "$demo/retrieved.hcp"
cmp "$demo/first/ciphertext.hcp" "$demo/retrieved.hcp"
"$wallet" open "$demo/first/key.bits" "$demo/retrieved.hcp"
```

At height two the live resource is `2`, and the spent IDs are `0` and `1`. Lookup by output ID finds the transfer that created the resource, including an output that has since been spent. It replays the history and verifies the complete encrypted cell before writing to a new file. Its printed digest matches the ciphertext digest printed by append on standard error.

The owner file is the local fixture's authorization for a spend at one history prefix. A proposer can reuse it in a different round or phase at that same parent. The file binds the chain, profile and width, input and output IDs, ciphertext SHA-256, state anchors and manifest. The surrounding packet and vote target retain round and phase. Updating the ciphertext, recipient or history requires preparing new bytes. The short `append` command prepares and submits a fixture authorization in round zero.

`get-ciphertext` accepts the 64-character lowercase SHA-256 of the canonical encrypted bytes. It reads one object, verifies the digest and ciphertext encoding, and creates a new output file. The caller can obtain that digest from a trusted record or from `resolve-ciphertext` after checking the history pin and output ID. Direct fetching discloses the requested digest to the store. The whole-history retrieval below allows the reader to choose the output offline.

### Read a bucket and select offline

For a private choice between the two ciphertexts, request the complete history at the active pin. The storage request identifies the history. The resource ID is an input only to the reader's offline command.

```sh
chain read-bucket "$store" "$second" "$demo/history.bucket"
chain select-bucket "$demo/history.bucket" "$second" 1 "$demo/offline-first.hcp"
chain select-bucket "$demo/history.bucket" "$second" 2 "$demo/offline-second.hcp"
cmp "$demo/first/ciphertext.hcp" "$demo/offline-first.hcp"
cmp "$demo/second/ciphertext.hcp" "$demo/offline-second.hcp"
```

At a given pin, every successful read returns the same bundle, including the archives for spent outputs. Keep the expected pin independently of the bundle. The reader verifies the history and replays its transfers before writing the selected ciphertext to a new file. Selection works after disconnecting from the store. An unknown resource or a damaged bundle fails locally. Retrying a download repeats the whole request. If the chain has advanced, the serving command rejects the stale pin. A saved bundle still works offline with its original pin.

The two commands exchange a local file. They buffer the entire bundle in memory, and the reader uses temporary disk space for the verified objects. The storage peer sees the history pin, bundle size, and timing and number of downloads. Choosing another resource from a saved bundle makes no further storage request. The [bounded loopback transport](../../../../runtime/vertra-network/README.md) carries the same bucket. Efficient private information retrieval remains open.

### Forward the bucket through three processes

Continue in the same Bash or Zsh shell with the saved `$demo/history.bucket`
and the history pin `$second`. Build the relay runner and key tool. For this
local example, create separate Ed25519 keys for A, B, and C.

```sh
lake build Protocol.Routing.LocalRelay
relay() { lake env lean --run Protocol/Routing/LocalRelay.lean "$@"; }
cargo build --locked --manifest-path ../runtime/hcp-relay-keys/Cargo.toml --target-dir "$demo/relay-build"
export HCP_RELAY_KEYS="$demo/relay-build/debug/hcp-relay-keys"
route_dir="$demo/route"
mkdir "$route_dir"
for id in a b c; do
  "$HCP_RELAY_KEYS" keygen "$route_dir/$id.key" "$route_dir/$id.pub"
done
a="$route_dir/a.pub"
b="$route_dir/b.pub"
c="$route_dir/c.pub"
```

Each participant signs its own advertisement for the session `read-1` and
epoch `1`. The labels `ab` and `bc` are the forwarding capability bytes that
each pair agrees on. Supply the public keys in the expected path order. The
planner verifies all three advertisements and prints the SHA-256 pin of the
approved route file.

```sh
relay advertise read-1 1 "$a" "$route_dir/a.key" - - "$b" ab "$route_dir/a.ad"
relay advertise read-1 1 "$b" "$route_dir/b.key" "$a" ab "$c" bc "$route_dir/b.ad"
relay advertise read-1 1 "$c" "$route_dir/c.key" "$b" bc - - "$route_dir/c.ad"
route="$route_dir/approved.route"
route_pin=$(relay plan read-1 1 "$route" "$a" "$route_dir/a.ad" "$b" "$route_dir/b.ad" "$c" "$route_dir/c.ad")
```

Give each process the route pin through trusted local configuration. A reads
the saved bucket. B reads A's signed packet from its pipe, verifies the
signature and signs the next handoff. C verifies B's signature and writes
the delivered bucket. The reader can now use the independent history pin to
replay the ledger and open the selected ciphertext offline.

```sh
set -o pipefail
relay hop "$route" "$route_pin" 0 "$a" "$route_dir/a.key" < "$demo/history.bucket" |
  relay hop "$route" "$route_pin" 1 "$b" "$route_dir/b.key" |
  relay hop "$route" "$route_pin" 2 "$c" - > "$demo/delivered.bucket"
cmp "$demo/history.bucket" "$demo/delivered.bucket"
chain select-bucket "$demo/delivered.bucket" "$second" 1 "$demo/routed-first.hcp"
cmp "$demo/first/ciphertext.hcp" "$demo/routed-first.hcp"
"$wallet" open "$demo/first/key.bits" "$demo/routed-first.hcp"
```

The handoff signature covers the route digest, edge position, and SHA-256
digest of the complete payload. B replaces A's signature with its own. C
therefore has evidence of B's handoff. Proving A's earlier participation
would require a separate receipt. Every participating process can see the
ordered relay public keys, session, epoch and capability labels in the
approved route file. The payload travels through each pipe in full, with the
wallet ciphertext still encrypted. Timing and size are observable. A valid
packet can be replayed on the same approved edge, and a relay can withhold
delivery. This example uses local pipes and keeps the route off the ledger.

### Sync a receiving replica

To keep the delivered history across restarts, initialize a separate store on
the receiver. Run `chain sync-bucket STORE CURRENT_PIN BUNDLE TARGET_PIN`
with the receiver's current pin and an independently obtained target history
pin. In this example, `$second` is the target pin and
`$demo/delivered.bucket` is the file written by C.

```sh
replica="$demo/replica"
replica_genesis=$(chain init "$replica")
chain sync-bucket "$replica" "$replica_genesis" "$demo/delivered.bucket" "$second"
chain status "$replica" "$second"
chain get "$replica" "$second" 1 "$demo/replica-first.hcp"
cmp "$demo/first/ciphertext.hcp" "$demo/replica-first.hcp"
```

Sync checks the receiver's active pin under its writer lock. It accepts the
same tip or an extension whose ordered stack roots begin with the receiver's
entire current list. It verifies the full bundle against the target pin and
replays every transfer from genesis before atomically publishing the target
as the receiver's active history. A stale current pin, a rollback, a fork,
or a failed check leaves the previous tip active. Verified objects staged
before a failure can remain in the store without being referenced by that tip.

After a successful import, an identical retry uses the new current pin.

```sh
chain sync-bucket "$replica" "$second" "$demo/delivered.bucket" "$second"
```

### Store and verifier assumptions

The store serializes cooperating writers. Append checks the expected pin inside the lock, replays the existing history, stages the new immutable objects, verifies the new stored transfer, and atomically replaces the `public-history` pointer. A stale pin, a double spend, a reused output ID, or an invalid ciphertext fails before pointer publication. The store keeps earlier indices and objects. If a process exits before publication it may leave unreferenced content-addressed objects. History-based reads take the active pin from the caller. Direct object reads take the expected SHA-256 address.

Schema V2 checks a positive square width, zero exact and information coordinates, and parity entries of ±2. The signed policy identifies the profile and width. Existing V1 records replay under their original canonical-cochain rules. A history may move from V1 to V2 once. An archived V1 packet following a V2 packet fails replay. The recipient wallet applies the unit-sign check before private recovery. This local profile uses deterministic owner and payload verifiers and fixture proposal hashes. Any local caller can construct their accepted test authorizations. SHA-256 names the stored archives and histories. Distributed voting, production ledger signatures, and production proof verification remain open.
