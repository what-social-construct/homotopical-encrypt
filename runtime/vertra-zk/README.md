# Vertra bounded transfer proof

This development profile uses Bellman Groth16 over BLS12-381 to authorize a seven-unit owned-resource transfer for either of two example ciphertexts. The standalone prover consumes a canonical private V2 witness. A fresh verifier needs the trusted verification key, the expected public input and the proof envelope. The Lean runner constructs the expected input from its genesis registry, ciphertext, current state, intended output and approved verification key. [Lean runner](../../lean/Protocol/Transfer/Owned/BoundedProof.lean)

## Reproduce

From the repository root, run

```sh
sh scripts/check_bounded_zk.sh
```

This creates a fresh local development setup in a temporary directory. To reuse a setup, pass its directory as the script's only argument. The script exercises the ordinary owned-resource transition checker, including its independent check for the example's public zero payload opening. It checks two possible recipients against the same geometry, changes the proof tag and role, and attempts to spend the consumed input again. [Reproduction script](../../scripts/check_bounded_zk.sh)

The original `prepare` and `verify` modes use ciphertext `(0,2,0)`. The additional `prepare-wallet` and `verify-wallet` modes use Paper 1's one-bit sampler with teaching key `1` and message `1`. Its ciphertext is `(0,0,+2)`. With target matrix `[1]`, message coefficient `z=1` and exact coordinate `a=0`, changing the private coexact opening `u` from −1 to +1 gives this second ciphertext. Each mode binds its ciphertext and spending policy into the authorization. The script proves both transfers with the same parameters, rejects a proof used with the other statement, and recovers the expected message from the wallet ciphertext using the Rust wallet. The examples start separately from the same funded genesis and publish their test opening material.

For separate processes, the release binary supports these commands. Each output path for setup or proving must be new.

```text
vertra-zk setup NEW_SETUP_DIRECTORY
vertra-zk prove PARAMS WITNESS EXPECTED_PUBLIC NEW_PROOF
vertra-zk verify TRUSTED_VK EXPECTED_PUBLIC PROOF
```

The low-level `verify` command takes the caller's expected statement. For ledger acceptance, the Lean runner constructs that statement itself and applies the resource and payload checks. The setup writes `params.bin` and `vk.bin`. Provision the trusted verification key independently of a submitted proof. The Lean runner also binds its SHA-256 digest into the signing metadata. The example publishes its fixture witness so anyone can reproduce it. Real owner credentials require private salt and opening material, enrollment, and an approved setup provenance. The development binary assumes its local setup generator, verifier executable and genesis registry are trusted.

## What the proof checks

| Input | Binding |
|---|---|
| Private source and target matrices, message coordinate `z`, openings `a,u` | Matrices are 1×1. Each signed input is −1, 0 or 1. The circuit enforces the two coupled equations for `z − Bu` and `Bz + u` over bounded signed wires. |
| Credential and snapshot | SHA-256 of the canonical salted source credential and of the canonical target matrix commitment with its private 32-byte nonce. The source salt is also 32 bytes. |
| Ciphertext | An exhaustive table of 75 canonical ciphertext hashes covers `a ∈ [−1,1]` and the two output coordinates in `[−2,2]`. The constrained arithmetic selects the row. |
| Exact authorization | The verifier hashes the full Lean key/message framing, including the V2 instance and canonical owner signing message. The circuit binds this digest to the credential through `SHA256("VERTRA_NATIVE_AUTH_TAG_V1" || salt || signing_input_digest)`. The verifier reconstructs the first four public digests and reads the fifth, the constrained tag, from the envelope. |

The fixed circuit has 246,605 constraints. The 264-byte envelope contains the versioned domain, a 32-byte authorization tag and a 192-byte compressed Groth16 proof. The tag is public and repeats for the same salt and signing input. Each of the five digests uses two public field elements. The envelope contains no witness, verification key or prover-selected transfer description. [Circuit](src/circuit.rs) · [Canonical byte reader](src/wire.rs)

The Gödel Squares descent criterion explains the recipient-change test. Two transfers can have identical geometry and different intended outputs. Lean proves that equality of the full encoded proof input implies equality of the instance, metadata and intent. At the digest boundary the implementation relies on SHA-256 collision resistance. [Descent criterion](https://github.com/what-social-construct/godel-squares/blob/2a55af9d15187c718b8df55dd03e87a820fed749/GodelSquares/Descent/Set.lean#L56) · [Vertra theorem](../../lean/Protocol/Transfer/PathSignature/NativeIntentBinding.lean)

This profile checks one owner relation and an independently decidable payload. The circuit tests check agreement with the native relation on this profile. A formal refinement proof for the Rust circuit, general private payload proofs, larger native profiles, production setup approval and the full release-simulation theorem remain open. The runner computes a local successor and checks replay against that state. The [validator runner](../vertra-validator/README.md) uses this same circuit and
a distinct input domain for the anchored owner message. The application reconstructs
the exact bytes from the funding and committee pins before calling the backend.
It rechecks the proof on stored history. The standalone proof commands still use
the original round-specific signing message.
