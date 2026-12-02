# Run a local chain

The local ledger starts with resource `0` worth seven units. Each accepted transfer spends one live resource and creates a fresh resource of equal value. The caller supplies its canonical Paper 1 ciphertext file. The ledger archives the complete ciphertext, its cell directory, and the checked transfer packet under SHA-256 addresses.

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
second=$(chain append "$store" "$first" 1 2 "$demo/second/ciphertext.hcp")
chain status "$store" "$second"
chain get "$store" "$second" 1 "$demo/retrieved.hcp"
cmp "$demo/first/ciphertext.hcp" "$demo/retrieved.hcp"
"$wallet" open "$demo/first/key.bits" "$demo/retrieved.hcp"
```

At height two the live resource is `2`, and the spent IDs are `0` and `1`. Lookup by output ID finds the transfer that created the resource, including an output that has since been spent. It replays the history and verifies the complete encrypted cell before writing to a new file. Its printed digest matches the ciphertext digest printed by append on standard error.

The store serializes cooperating writers. Append checks the expected pin inside the lock, replays the existing history, stages the new immutable objects, verifies the new stored transfer, and atomically replaces the `public-history` pointer. A stale pin, a double spend, a reused output ID, or an invalid ciphertext fails before pointer publication. The store keeps earlier indices and objects. If a process exits before publication it may leave unreferenced content-addressed objects. Reads take the active history pin from the caller.

The ledger checks the canonical ciphertext encoding at its declared dimensions. Private message recovery belongs to the recipient wallet. This local profile uses deterministic owner and payload verifiers and fixture proposal hashes. Any local caller can construct their accepted test authorizations. SHA-256 names the stored archives and histories. Distributed voting, secure signatures, and production proof verification are separate implementation work.
