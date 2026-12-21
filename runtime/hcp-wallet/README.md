# Local fresh-sign wallet

This Rust executable seals and opens bit strings for Paper 1's identity-matrix profile on macOS and Linux. The public scale is 1 and the exact coordinate is 0. Each seal draws a new independent sign per message bit from the operating system. A recipient needs the corresponding private sign file through a separate trusted channel.

```sh
cargo build --locked --manifest-path runtime/hcp-wallet/Cargo.toml
wallet=runtime/hcp-wallet/target/debug/hcp-wallet
work=$(mktemp -d)
printf '101\n' > "$work/message.bits"
"$wallet" seal "$work/message.bits" "$work/private"
"$wallet" check 3 "$work/private/ciphertext.hcp"
"$wallet" open "$work/private/key.bits" "$work/private/ciphertext.hcp"
```

`seal` creates a new owner-only directory and refuses an existing destination. Pass only `ciphertext.hcp` to the ledger. Given the profile's expected positive bit width, `check` succeeds silently if the complete bytes encode the matching dimensions, zero exact and information coordinates, and one canonical parity of +2 or -2 per bit. Anyone can run this check. `open` runs the same check with the private key's width before returning the message bits. A different same-width key gives a different possible message. This file format supplies confidentiality for the one-use ciphertext view. Owner authorization and transfer integrity belong to the ledger's verifier.

The [local chain walkthrough](../../lean/Protocol/Storage/PublicStack/LocalChain.md) covers append, cold replay, and retrieval by resource. From the repository root, run `sh scripts/check_local_chain.sh` to compare Rust ciphertext and recovery with Lean and check an archived transfer end to end.
