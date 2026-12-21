# Resuming a private trade

This design note explores a possible application beyond the [Paper 2 transfer](README.md).
The [loopback runner](../../runtime/vertra-network/README.md) checks delivery of a
pinned history. It does not implement escrow or recognize a counterparty after an address change.

Suppose two traders have agreed on terms and funded escrow. After a
disconnect, one reconnects at a different onion address. What evidence
lets the counterparty recognize the trade and authorize its next step?
Haveno documents how an address change can break recognition. Its
publishers supply initial application peers, while Tor supplies its own
relay directory. The archived sheaf-onion design also selected from a
relay list. The client checks a supplied route off chain using the local
advertisements of the relays along it.
[Haveno connectivity](https://docs.haveno.exchange/users/connectivity/hardened-tor/) · [Publisher roles](https://docs.haveno.exchange/overview/roles/publishers/) · [Tor relay discovery](https://spec.torproject.org/intro/index.html) · [Archived design](../../docs/archive/STORAGE_AND_ROUTING.md#routing-process)

The client supplies the ordered relay IDs and the expected session and
epoch. Each advertisement carries a signature over the issuer ID, session,
epoch and local handoffs. The verifier checks it against the issuer's
registered key. Lean proves that adjacent relays on an accepted route name
one another in the forwarding direction and agree on the capability bytes
for that hop. The first relay has no incoming hop and the last has no
outgoing hop. In the three-relay fixture, the same endpoints can authorize
a second middle relay in the same session. The original middle relay's
advertisement fails on the new route.
[Route verifier and handoff theorem](../../lean/Protocol/Routing/Handoff.lean) · [Three-relay example](../../lean/Protocol/Routing/Examples.lean)

The local runner checks Ed25519 signatures on the advertisements and hashes
the accepted route file. On a three-process pipe, the middle relay verifies
the sender's signature over the route hash, edge index and SHA-256 digest of
the full bucket. It signs for the next edge and forwards the bytes. The
recipient checks the middle relay's signature, then verifies the bucket
against its independently trusted history pin before selecting a cell offline.
Each process has the approved route file. A previously signed packet can be
replayed on the same edge under the same pin. Network discovery, onion
transport and trade resumption after an address change remain open.
[Local relay runner](../../lean/Protocol/Routing/LocalRelay.lean) · [Bucket delivery walkthrough](../../lean/Protocol/Storage/PublicStack/LocalChain.md)

The storage gluing theorem gives a unique lookup on the union of two
directory patches checked under one authority. Resuming a trade also
requires agreement on its terms, escrow and predecessor state. Haveno
releases funds from a Monero 2-of-3 wallet. For the external payment leg, the example must
specify whose acknowledgment of receipt or dispute decision authorizes the transition.
Using Vertra for escrow would require its own release and dispute rules.
[Storage gluing](../../lean/Protocol/Storage/CellDirectory/Patch.lean#L129) · [Checked update](../../lean/Protocol/Transfer/Owned.lean#L245) · [Haveno trade protocol](https://docs.haveno.exchange/overview/trade-protocol/)

Keep SHA-256 for fetching the complete encrypted cell. Restore can reuse
verified bytes after a disconnect. The same signed session identifier lets
an observer link advertisements from one session. A repeated cell digest
can also link requests across sessions. Specify what the counterparty,
colluding relays and storage peer each see, including timing, sizes and public
certificates. The privacy target is indistinguishability of two permitted
communication associations with the same allowed leakage. Multiple
executions consistent with one view establish ambiguity alone. Using homotopy
here would require a proof that equivalent executions induce computationally
indistinguishable views for the specified observer.
[Restore](../../lean/Protocol/Storage/PublicStack/Restore.lean#L43) · [Existing conditional message-recovery bound](../../lean/Protocol/Transfer/PathSignature/NativeCommittedRelease/Simulation.lean#L156)

The private operator commitment already takes a hash backend and a private
32-byte nonce. For a hybrid profile, require the certificate to bind its
openings to the same ciphertext, operator context and action. Two digests
can preserve binding if either hash resists collisions when the verifier
checks both on the same canonical input. A hash of an algebraic commitment
preserves any ambiguity in its openings. Publishing a second component
requires a hiding argument for the joint view. The approved profile should
fix the algorithms, domains, encodings, widths and required checks. A
two-digest encoding must specify each digest width separately from the nonce length.
Compare the cost of hashing retrieved bytes, proving an opening, and
transmitting the proof before selecting an inner commitment.
[Operator opening](../../lean/Protocol/Storage/OperatorCommitment.lean#L40) · [Verifier profile](../../lean/Protocol/Transfer/Certificates/Profile.lean#L39)
