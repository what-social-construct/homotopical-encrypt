# Vertra networking

Three transports use pinned mutual TLS. They carry different messages and
give different assurances.

| Transport | Payload | Completion means |
| --- | --- | --- |
| [Payment submission](#submit-payment-references) | Signed references through either of two approved relays, or one legacy relay | The adjacent receiver accepted the envelope |
| [Object fetch](#fetch-public-objects-by-digest) | Public bytes from an authorized mirror | The bytes match the caller's SHA-256 address |
| [History delivery](#deliver-a-pinned-history) | A signed history bucket via a preapproved route | In the honest fixture the recipient checked and synchronized the history |

The original signed history transport remains loopback-only. Object and
submission commands also support operator-provisioned IPv4 endpoints.
All socket tests here use loopback. The [independent-host guide](../vertra-consensus/HOSTS.md)
covers role provisioning, public enrollment, payment delivery and recovery.

For validator-to-validator traffic, the [peer](../vertra-consensus/peer.py)
sends signed public snapshots over TCP. A busy link retains the latest
pending update and sends it when the connection is free. The
[missed-proposer exercise](../vertra-consensus/README.md#after-a-silent-proposer)
checks when a buffered certificate becomes usable, which votes reach
each peer and how a returning validator learns the result.

## Submit payment references

Run the [transport tests](test_submission.py) from the repository root
with Python 3.9 or newer and the OpenSSL command line on a POSIX host.

```sh
python3 -B runtime/vertra-network/test_submission.py -v
sh scripts/check_vertra_consensus.sh --routed
sh scripts/check_vertra_consensus.sh --follow
sh scripts/check_vertra_consensus.sh --rejoin
sh scripts/check_vertra_consensus.sh --resend
sh scripts/check_vertra_consensus.sh --handoff
sh scripts/check_vertra_consensus.sh --precommit --funded
```

The [combined exercise](../vertra-consensus/README.md#recovering-both-payments-after-controller-and-voter-exits)
resumes a stopped relay update at one checkpoint and reuses the new
route after interrupting a locked voter at the next height.

The shell commands run funded payments and require the repository's
Rust and Lean toolchains. The [routed fixture](../vertra-consensus/routed.py)
provisions a separate reading source, two relay queues, four validators,
two mirrors, an issuer and a reader. It checks that the queued envelopes
agree, stops the issuer, delivers through the primary and then takes it
offline. A backup retry must preserve the same inbox entry. The
[recovery comparison](../vertra-consensus/routed_recovery.py) interrupts
a budgeted extension download, stops a mirror and compares the resumed
reader with a cold replay after both mirrors stop. All of these processes
run on **one loopback host**.

The [`--follow` exercise](../vertra-consensus/HOSTS.md#follow-a-round-six-decision-locally)
uses a local signal to stagger peer launches after admission. Height one
must settle in round six. A reader verifies that checkpoint before the
next payment. The same validators and guards continue at height two,
with the backup forwarding the queued references while the issuer is
offline. The staged launcher rejects remote operation. The station
commands, TLS pins and relay protocol for independent hosts are unchanged.

The [`--rejoin` exercise](../vertra-consensus/README.md#restarting-before-the-first-vote)
stops a station after checking the payment but before the first vote.
The backup's exact retry preserves the inbox and consumes another
attempt. During catch-up the restarted peer receives three old frames
over loopback TCP. A repeated current report counts for one sender.
A second current sender completes the jump. The issuer stays offline.

In the [reserved prevote exercise](../vertra-consensus/README.md#restarting-after-reserving-a-prevote)
the backup repeats the authenticated handoff after an interruption.
The [validator](../vertra-validator/README.md#checking-one-height-without-a-network)
rechecks local inputs under the original guard. Both uninterrupted peers
must receive the same reserved share in the replacement's first update.
A second submission attempt and a repeated vote have different effects.
The relay charges the attempt. Consensus counts the signer once.

The [`--handoff` exercise](../vertra-consensus/README.md#restarting-after-the-first-delivery)
changes the backup's TLS key and certificate at its existing endpoint
between two payments. It tests the old and new client certificates
against submissions authorized for each route. New traffic needs a
fresh issuer signature. The first payment's original references and
attempt logs are checked against the **old** public configuration, while
its ledger evidence stays readable under the unchanged committee.
The [local installer](../vertra-consensus/BACKUP_INSTALL.md) can
recover after the controller exits during the public update. With
services stopped and the replacement keys already staged, a fresh
process checks an independently saved approval digest and continues
in the approved order. The test interrupts two controllers, then
checks that a completed retry replaces no files.
[Loopback test](../vertra-consensus/test_rotation.py) ·
[Offline verification](../vertra-consensus/rotation_report.py)

### Roles and trust

Each path has two authenticated hops. The issuer submits to a relay, which
stores the signed envelope before acknowledging it. A separate forwarding
command can later deliver those bytes to the designated validator. The
validator fetches the objects from mirrors and checks the payment before
voting. Consensus peers exchange separately signed public messages over
TCP. Neither the relay nor the mirror gets a consensus vote.

Each payment endpoint needs its own `HOME/tls/tls.pem` and `HOME/tls/tls.key`.
For V2, the [installer](../vertra-consensus/provision.py) places the issuer's
public signing key `issuer.pub`, seven TLS certificates (`issuer.pem`,
`relay.pem`, `backup.pem` and `v0.pem` through `v3.pem`) and `route.json`
in `HOME/trust/`. The route maps `relay`, `backup` and `v0` through `v3` to
distinct `IP:PORT` strings. Only the issuer needs `HOME/issuer.seed`.
Set `VERTRA_KEYS` to the built
[signing helper](../hcp-relay-keys/README.md) or put it on `PATH`.

The [spectral source](../vertra-consensus/observation.py) has a separate
Ed25519 seed and no network listener. Its `observation.pub` goes into
`HOME/registry/` on the four validators, issuer and reader **before**
committee enrollment. The committee pin and possession proofs then
cover the source key. The issuer supplies the source with the cell and
both proof files. The source supplies canonical decimal ticks in its own
input directory and runs `sign`, which replaces `ticks` with a 283-byte
signed record. Copy the signed file back to the issuer before publication.

```text
python3 runtime/vertra-consensus/observation.py init SOURCE_HOME PUBLIC_DIR
python3 runtime/vertra-consensus/observation.py sign SOURCE_HOME COMMITTEE HEIGHT PARENT INPUTS
```

The source signs the `vertra/spectral/v1` profile, epoch, height, committee,
parent checkpoint, cell digest, both proof digests in slot order and tick
count. The station checks the signature against the fetched files and
passes the intact binary `ticks` file to [Lean](../../lean/Protocol/Consensus/Observation.lean).
Admission checks both slots against that record. The archive carries its
original bytes, so cold replay verifies the source and selected candidate
using only the chosen proof and the other proof's signed digest.
A valid signature authenticates the supplied
reading. It cannot establish measurement accuracy. See the
[host guide](../vertra-consensus/HOSTS.md#authenticate-the-spectral-reading)
for the signing and exchange procedure.

### Delivery and failover

Use the following command forms from the repository root on their respective
hosts. Start both queue processes first. Supply the trusted committee pin,
height and parent checkpoint on each host, using `genesis` at height one.
Publish the public files on the mirrors separately. Start the configured
[validator station](../vertra-consensus/station.py) before forwarding.
For approved non-loopback endpoints append `--allow-remote` to each
dispatcher command. Use either relay for a particular forwarding attempt.

```text
python3 runtime/vertra-consensus/dispatch.py queue RELAY_HOME COMMITTEE HEIGHT PARENT
python3 runtime/vertra-consensus/dispatch.py queue BACKUP_HOME COMMITTEE HEIGHT PARENT
python3 runtime/vertra-consensus/dispatch.py publish ISSUER_HOME COMMITTEE HEIGHT PARENT INPUTS
python3 runtime/vertra-consensus/dispatch.py forward RELAY_HOME COMMITTEE HEIGHT PARENT ID
python3 runtime/vertra-consensus/dispatch.py forward BACKUP_HOME COMMITTEE HEIGHT PARENT ID
```

The [dispatcher](../vertra-consensus/dispatch.py) signs one 343-byte
envelope per validator over the SHA-256 addresses of `cell`, `ticks`,
`1.proof` and `2.proof` in that order. It binds the committee, epoch,
height, parent, recipient, route digest and validity interval.

- **V2** uses `VERTRA_PAYMENT_REFS_V2`. The route digest binds the
  attempt limit, issuer TLS identity, then the TLS identities and IPv4
  endpoints of the primary, backup and intended validator in that order.
  The issuer checks the signed spectral record and input digests before
  publishing. Only counts from 100 through 400 pass this early check.
  Counts 99 and 401 give `hold observation=Undetermined`. All other counts
  outside the range give `reject observation=Invalid`. Both stop the CLI
  with a nonzero exit before queueing. A new signed reading can then use
  the same proofs. Lean independently checks the judgment at admission.
  The issuer contacts the two relays in parallel with the **same
  bytes** for each ID. A transport failure does not skip the other relay
  or later recipients. If any of eight acknowledgements is missing,
  `publish` reports the count and missing deliveries and exits nonzero.
  Some copies can already be durable. Retry publication with the same
  inputs.
- **V1** uses `VERTRA_PAYMENT_REFS_V1` and binds the issuer, one relay
  and recipient leaf fingerprints. Omit the backup role, endpoint and
  certificate together. V1 can also use a registered spectral source.
  Only a legacy registry without an observation key permits unsigned
  decimal ticks. V2 provisioning requires that key.

Run `forward` for each ID from 0 through 3. The relay verifies the signed
context again and takes the target address from local policy. A submission
cannot select an arbitrary forwarding host or file path. For V2 the station
trusts exactly the two approved relay leaves. Delivery from either one uses
the same queue entry. The operator initiates failover by running `forward`
on the other relay. There is no route discovery or automatic health check.

**Attempts.** Each V2 relay permits four forwards per recipient and
payment. Under the local queue lock it syncs an attempt record before
connecting. Failed connections, interrupted sends and lost receipts can
consume attempts. The two counters are independent. Neither a relay restart
nor a renewed validity interval replenishes them. The cap depends on each
relay preserving its local queue and `.attempts` file. It does not limit
issuer publication attempts or constrain a dishonest relay. V1 has no
forwarding counter.

**Validity.** Keep clocks synchronized. The default lifetime is 1,800
seconds. Use `--lifetime SECONDS` for a value from 1 through 3,600. Within
the signed interval a retry reuses the exact stored envelope. After expiry
restart the queues as needed and repeat `publish` using the same four input
files. The next validity interval can begin at or after the old expiry.
A changed reference conflicts with the stored payment. Repeat `forward`
for waiting validators with attempts available. The station checks the
window during retrieval and Lean checks again at admission. Renewal
preserves votes and locks. Each peer keeps its own [lock and switch
certificates](../vertra-consensus/README.md#signer-recovery) across
restarts. Relay queues and mirror bundles do not back up that evidence.

The [hop protocol](submission.py) uses a four-byte big-endian body length,
then ASCII `VERTRA_SUBMIT_V1` and the unchanged, nonempty envelope.
The 1 MiB body cap includes the domain. The receiver applies any smaller
application limit before allocating the body. The dispatcher sets the inner
limit to 343 bytes and requires exactly that length. The receiver allows
20 seconds for the whole frame. After the acceptance callback succeeds, it sends
`VERTRA_SUBMIT_ACK_V1` followed by the raw SHA-256 digest of the body.
The V2 sender uses a **five-second deadline per hop** across connection,
TLS, transmission and receipt. V1 uses the transport default of 480 seconds
for the receipt alone. A missing receipt leaves the outcome uncertain.
A queue receipt covers only that hop. Forwarding, object availability,
admission and consensus each require their own checks.

### Address and identity policy

The command lines require `--allow-remote` for non-loopback addresses.
Use canonical dotted-decimal IPv4 literals and ports 1–65535. Wildcard
binds, hostnames, multicast and reserved high addresses are rejected.
Listeners and clients verify the exact configured TLS leaf certificates.
Keep keys and trust configuration private to their roles and provision the
pins independently. The [dispatch tests](../vertra-consensus/test_dispatch.py)
cover lost receipts, cross-route retries and concurrent attempts. The
[transport tests](test_submission.py) cover mutual authentication, bad
framing, callback failure and incorrect receipts. They exercise no public
listeners, certificate rotation, network discovery or anonymous routing.

## Deliver a pinned history

From the repository root, run the integration test with Lean, Cargo,
Python 3.9 or newer and the OpenSSL command line available.

```sh
sh scripts/check_vertra_network.sh
```

The test seals one bit, transfers the seven units from resource 0 to resource
1, and saves the complete history bucket. The original store then goes
offline. A, B, C and D approve two routes in one session and epoch. Each
attempt uses three fresh processes and two mutually authenticated TLS
connections on IPv4 loopback.

1. On A → B → C, A disconnects after sending its packet, before receiving an
   acknowledgement. C verifies the bucket and activates its history.
2. A cannot use the first route pin with the second route file. D rejects
   the old A → B envelope even when A delivers it on the correct authenticated
   A → D connection. The active history stays unchanged.
3. A signs a fresh handoff for A → D → C, then retries A → B → C. The test
   compares every accepted bucket byte for byte with the saved original.
   C must retain the same active history pointer, height one and one spent
   input. The wallet recovers the bit offline.

The test also rejects a changed port or peer, a wrong TLS client, a wrong
history pin and invalid frame lengths. The alternate path is provisioned in
advance. The example retries **delivery of an accepted history**. It does
not elect a new proposer or repeat the transfer.

### Inputs and checks

[The fixture](check.py) provisions an Ed25519 relay key pair and a separate
one-day self-signed TLS certificate and key for each peer. It reserves
the listening sockets for B, D and C before collecting the signed advertisements.
Both paths reuse A's and C's identities and C's listening address.
Each edge uses these ASCII capability bytes, with a decimal port and two
lowercase SHA-256 digests of DER certificates in sending order.

```text
vertra-bucket-tls-v1/127.0.0.1:PORT/SENDER_CERT_DIGEST/RECEIVER_CERT_DIGEST
```

Both adjacent Ed25519 issuers sign this label and identify each other. The
[Lean route planner](../../lean/Protocol/Routing/LocalRelay.lean) verifies
the signed advertisements against the configured path, session and epoch.
Every worker needs the approved route and an independently trusted route
digest. The `tcp-hop` command checks the local identity, route pin and exact
incoming and outgoing labels before releasing any bytes. The ordinary
`hop` command for pipes is unchanged.

[The transport](network.py) checks both TLS certificates against the
configured pair and restricts the destination to the specified loopback
listener. Client source ports are ephemeral. Each connection carries one
four-byte big-endian length followed by the existing signed handoff, up to
1 MiB including its signature and domain. The reader rejects zero and
oversized declarations before allocating the body. It buffers one packet
and fails on early EOF. A socket operation has 20 seconds for ordinary I/O.
The listener allows 280 seconds for upstream work. An individual Lean
command has 120 seconds and the recipient's replay has 180. The sender
allows up to 480 seconds for the full chain of acknowledgements.
The middle relay verifies A's signature and signs for C. C checks that relay's
signature and invokes [ledger sync](../../lean/Protocol/Storage/PublicStack/LocalChain.md#sync-a-receiving-replica)
using the expected local parent and independently supplied target history
pin. It allows the target as the current pin on retry, then rechecks the
entire delivery. A different local tip fails closed.

C acknowledges the SHA-256 of the incoming signed packet over its TLS link
only after sync succeeds. B or D acknowledges its own incoming packet after
C's reply. These acknowledgements are local to each link. A cannot prove that
an untrusted relay forwarded anything. Duplicate packets can cross the network
and trigger verification again. The ledger gives an identical retry one
state effect.

This development test uses the local ledger's fixture authorization. The
worker processes run under one operating-system account and share a test
filesystem. The planner supplies the full route, each relay sees the entire
bucket, and connection sizes and timing remain observable. The planner checks
the requested epoch during setup. The example has no capability-expiry check
at delivery, peer discovery, onion routing or anonymity guarantee. Multi-host
deployment, durable queues, certificate rotation and consensus are outside
this test.

## Deliver a certified bucket

The validator test uses a second recipient adapter. From `lean/`, provide
an initialized receiving store at `CURRENT_PIN`, the sender's archived bucket,
and independently provision the committee, certificate and target pin at C.

```sh
lake env python3 ../runtime/vertra-network/check.py certified \
  REGISTRY COMMITTEE_PIN STORE CURRENT_PIN BUCKET TARGET_PIN CERTIFICATE_FILE
```

The process inherits `VERTRA_ZK` and `VERTRA_KEYS`. The relay helper can
be selected separately with `HCP_RELAY_KEYS`. After the same TLS and signed
handoff checks, C invokes the [validator runner](../vertra-validator/Run.lean)
with `sync` on each delivery through either relay. Only the signed bucket
travels over the two TLS links. C checks the same locally supplied
certificate, committee and history pins every time. Both retries must leave
the active history pointer unchanged. A verification failure never falls
back to the local fixture.

## Fetch public objects by digest

Run the [standalone object tests](test_objects.py) from the repository root
with Python 3.9 or newer, OpenSSL and permission to bind loopback sockets
on a POSIX host. The second command runs these tests as part of the
[live consensus fixture](../vertra-consensus/live.py) with Lean and Cargo.

```sh
python3 -B runtime/vertra-network/test_objects.py -v
sh scripts/check_vertra_consensus.sh --live
```

The `--live` fixture provisions two mirrors and separate TLS identities for four
validators and a recovery reader. It publishes the ciphertext cell, proofs
and legacy unsigned tick input at each height, then takes the source
directories offline. The `--routed`, `--follow` and `--rejoin` runs use the signed record
and add the issuer as a sixth mirror client.
The application supplies a mapping from local filenames to SHA-256 digests.
The reader tries the configured mirrors in order and checks the complete
response against the requested digest. The committee and checkpoint pins
come from the caller. Validators still check the evidence and replay the
ledger before accepting state.

For a retry, `objects.obtain` reads a private staging directory with the
same lowercase digest names as the ledger's object store. It rechecks each
complete file before reuse and fetches a replacement on a miss or mismatch.
The live run starts a fresh cache for each validator and payment, including
when the teaching ciphertext happens to be identical. Each attempt gets a
new input directory. An incomplete attempt cannot supply stale filenames
to the checker. The recovery reader shares one cache across both bundles.
Resumption works between objects. A partial frame must be fetched again.

At height two the fixture corrupts one copy of the cell and removes the
other. Validator 0 must hold at height one with its signing state unchanged.
After one copy returns, the other validators can fetch it and the recovery
reader can verify a repair of the damaged mirror. For cold recovery the
fixture publishes both checkpoint bundles, takes the validator stores and
one mirror offline, and downloads both bundles from the remaining mirror.
It then stops that mirror before checking restoration and rollback rejection.

### Fetch a checked continuation

A reader with a verified nonempty prefix can request just the new blocks.
Use the [host procedure](../vertra-consensus/HOSTS.md#continue-from-a-checked-prefix)
to run `anchor` locally and `export-suffix` on the sender. The reader
must retain its own replay result with the trusted committee and checkpoint
pins. A sender can compute the same digest from public bytes. Never accept
an anchor from a mirror or inventory.

Use the same positive prefix height below the target height on both
[bundle commands](../vertra-consensus/bundle.py). From the repository root
run the first on the exporter and the second on the reader.

```text
python3 runtime/vertra-consensus/bundle.py index EXPORT HEIGHT --after-height PRIOR_HEIGHT > INVENTORY
python3 runtime/vertra-consensus/bundle.py fetch HOME 4 INVENTORY HEIGHT TARGET_PIN DEST --after-height PRIOR_HEIGHT
```

Save the inventory outside the export directory. Copy it to the reader
and publish the export files on each mirror. They comprise `checkpoint.bin`, the complete
`history.index`, `suffix.bucket` and one `H.rounds` file per new height
using absolute heights. The existing object protocol and size limits apply.
For non-loopback mirrors append `--allow-remote` to `fetch`. Use a new
destination. The fetcher checks the inventory against the requested
heights, expected filenames and target checkpoint pin.
Lean's `restore-suffix` checks the local prefix and evidence, strict
extension, new blocks and independently pinned target before activation.

If the local restore reply is lost, keep the original pins and token.
From `lean/` on the reader, run

```text
lake env lean --run ../runtime/vertra-validator/Series.lean recover-suffix REGISTRY COMMITTEE STORE PRIOR_PIN TOKEN DEST TARGET_PIN
```

The [recovery procedure](../vertra-consensus/HOSTS.md#resolve-a-lost-suffix-acknowledgement)
checks the active history under one writer lock. When the prior checkpoint
is still active, the reader verifies the downloaded extension and returns
`recovery=published`. When the target is active, it replays the full local
history, verifies the exact prior checkpoint and returns
`recovery=already-active` without reading `DEST` or replacing any evidence.
Both paths require the original prefix token. An unrelated tip or failed
check stops recovery. After success, run `anchor` at the new checkpoint
before extending it again. No mirror receives or issues a prefix token.

### Transfer a suffix in pieces

The [piece fetcher](../vertra-consensus/pieces.py) splits each public
suffix file independently. Each piece uses the same digest-addressed GET
and pinned mutual TLS as a whole object. The mirror needs no new service.
From the repository root, run `index` on each mirror with the same export
and piece size. Then run `fetch` on the reader with the inventory and its
independently approved target checkpoint digest.

```text
python3 runtime/vertra-consensus/pieces.py index EXPORT HEIGHT AFTER_HEIGHT CHUNK_SIZE MIRROR > INVENTORY
python3 runtime/vertra-consensus/pieces.py fetch HOME 4 INVENTORY HEIGHT AFTER_HEIGHT TARGET_PIN DEST [--budget BYTES] [--allow-remote]
```

`MIRROR` is the directory served by `objects.py`, separate from `EXPORT`.
Send the canonical inventory to the reader separately. Preserve the compact
JSON and final newline. `VERTRA_PIECES_V1` records the two heights, piece
size, exact filenames and each file's length, SHA-256 digest and ordered
list of piece digests. It carries no prefix token. The inventory is a
lookup aid. Use trusted local pins and the [reader procedure](../vertra-consensus/HOSTS.md#resume-a-suffix-by-piece)
to verify the extension in Lean before accepting it.

| Constraint | Limit |
|---|---|
| Heights | `1 ≤ AFTER_HEIGHT < HEIGHT ≤ 4096` |
| Configured piece size | 256–65,536 bytes, with a possibly shorter last piece per file |
| Inventory | 512 KiB and at most 8,192 piece references including repeats |
| `checkpoint.bin` | 8,192 bytes |
| `history.index` and `suffix.bucket` | 1,048,575 bytes each |
| `H.rounds` | 844 bytes each, one per new height |

Every file must be nonempty. Indexing rejects extra entries, symlinked
files and multiple links. During fetch each complete verified piece can
survive a process restart in `HOME/recovery/objects`. An incomplete frame
must be fetched again. A new process rechecks the cache, file digests and
ordinary suffix index before renaming the assembled directory to a fresh
`DEST`. The JSON byte counters measure verified payload and inventory
bytes separately. They exclude rejected responses and protocol overhead.
Chunking does not raise the ledger's file limits or guarantee availability.
Run the [offline process-restart tests](../vertra-consensus/test_pieces.py)
with `python3 -B runtime/vertra-consensus/test_pieces.py -v`.

### Limit a resumed transfer

Set `--budget BYTES` on the first fetch and repeat the same limit on
every retry. Use a positive integer up to `2^63 − 1` covering at least
the canonical inventory length. The [budget record](../vertra-consensus/budget.py)
binds those exact inventory bytes and the limit to the target checkpoint
and both heights in `HOME/recovery/piece-budgets/`. The same home can
serve other requests independently. Concurrent fetches of one request
serialize through its lock. A changed inventory, changed limit or omitted
flag cannot reset a budgeted request.

One canonical inventory is charged once. For a missing or damaged cache
entry, the client persists a reservation of the declared piece length
before the first GET. A fallback mirror uses the same reservation. All
mirrors together can yield one accepted payload for that miss. A failed
attempt, crash or lost cache write receives no refund. If the next piece
would exceed the limit, the client makes no GET for it and publishes no
destination. Fully cached retries can still finish at zero balance.

In a successful report `network_bytes` counts verified GET payload for the
current invocation. The cumulative `budget.spent_bytes` equals
`budget.metadata_bytes + budget.reserved_bytes` and may include attempts
that returned nothing. Failed response bytes, handshakes, framing and
inventory distribution are outside this allowance. It assumes cooperating
local processes and intact private records. It supplies no wire-level
bandwidth bound or defense against rollback of the entire home.

The [routed regression](../vertra-consensus/test_routed_recovery.py) also
stops a child after its first reservation and before any connection or
cache write. For a fresh cache and no further losses, completion requires
the inventory length, one copy of each distinct piece and the forfeited
reservation. Two isolated client caches for the same reader test that exact
sum and one byte less. The smaller allowance must stop before contacting
either mirror for the last missing piece. A new process then makes no
provider calls. The exact allowance must yield the entire suffix at zero
balance. In both funded exercises the reader passes that suffix to the
offline ledger checker. The restored history and the full replay must
agree on both certificate pairs byte for byte and produce the same
wallet cell. See the [report guide](../vertra-consensus/HOSTS.md#read-the-routed-allowance-comparison).

Run the focused test from the repository root with permission to bind two
loopback listeners. It uses synthetic ledger files and real TLS transfers.

```sh
python3 -B runtime/vertra-consensus/test_routed_recovery.py -v
```

### Publish and serve a mirror

Run the [object commands](objects.py) from the repository root on the
mirror host. Copy only the intended public inputs or exported checkpoint
files to that host. Select individual files for local import. For example,
with a prepared `inputs` directory and a preconfigured TLS identity, run

```sh
python3 runtime/vertra-network/objects.py publish public \
  inputs/cell inputs/ticks inputs/1.proof inputs/2.proof
python3 runtime/vertra-network/objects.py --bind 127.0.0.1:8443 \
  mirror-tls public v0.pem v1.pem v2.pem v3.pem reader.pem issuer.pem
```

The importer reads each bounded regular file, computes its SHA-256 digest,
installs the bytes under the lowercase digest and prints the digest and
supplied filename. It refuses symlinks, hard-linked files, special files and
oversized input. Publication is atomic per object. If a later file fails,
earlier imports remain available. A repeated import can repair a corrupt
copy. Never import private keys, witnesses or validator state.

The server also accepts an inherited socket descriptor. `KEYS` contains
`tls.pem` and `tls.key`. Supply 1–256 client certificates in index order.
For a preconfigured non-loopback interface use `--allow-remote` and an
explicit address. The same opt-in applies to inherited listeners.

```text
python3 runtime/vertra-network/objects.py publish DIRECTORY FILE...
python3 runtime/vertra-network/objects.py [--allow-remote] --bind IP:PORT KEYS DIRECTORY CLIENT_PEM...
python3 runtime/vertra-network/objects.py [--allow-remote] FD KEYS DIRECTORY CLIENT_PEM...
```

The station can read up to eight `IP:PORT` strings in `trust/mirrors.json`
with certificates in matching order. The provisioning CLI supports one or
two mirrors, `trust/mirror-0.pem` and optionally `trust/mirror-1.pem`.
Each validator uses its ID as its client certificate slot. The routed
exercise assigns slot 4 to the reader and 5 to the issuer. A Python caller can supply
`objects.Source(port, certificate_pem, host)`. The default host is
`127.0.0.1`.

### Object protocol

1. The client sends a one-byte, zero-based certificate index before TLS.
   This public hint selects the expected client certificate. The handshake
   must authenticate both pinned certificates.
2. Inside TLS each message has a four-byte big-endian length. The only
   request body is ASCII `VERTRA_GET_V1` followed by one raw 32-byte
   SHA-256 digest. The provider rejects any other declared length before
   reading the body. It opens a regular file named by the lowercase hex
   digest in the public directory and verifies its contents.
3. The response body is either a single `0x00` for an unavailable object or
   `0x01` followed by the bytes. The 1 MiB frame limit includes the status
   byte, leaving at most **1,048,575 object bytes**. Empty objects are valid.
   Each frame read has a 20-second deadline. Each connection serves one
   request. A local publication or repair verifies the digest before
   atomically replacing a file. The wire protocol has no upload operation.

The standalone tests exercise wrong client identities and server pins,
invalid or truncated frames, size limits, substituted replies, fallback,
resumption, corruption, local import and repair. They also check that a
mirror refuses symlinks and FIFOs. The fixture assumes trusted local
configuration and dedicated public directories. A mirror sees the
requested digest, timing and client identity.
Mirrors can withhold objects. The tests establish no guarantee of retention,
availability under load, private retrieval, peer discovery or independent
failure domains across hosts.
