# Run Vertra on independently provisioned hosts

This guide walks through a two-payment development exercise. The issuer
prepares two possible spends at each height. A separate source signs a
spectral reading for that pair. Two relays each queue the same signed
references, mirrors serve the public bytes, and four validators verify the
proposals and run consensus. A reader can recover from a pinned checkpoint
after the issuer, source, relays and validators go offline.

Use a controlled network. To try the [routed fixture](routed.py) first,
run `sh scripts/check_vertra_consensus.sh --routed` from the repository
root. It uses the same provisioning functions, switches relays after
publication, and exercises restart and cold replay. Its separate processes
and role directories live on **one loopback host**. The independent-host
commands below describe a deployment procedure. The fixture does not
measure deployment across machines.

### Follow a round-six decision locally

For a funded two-payment run with a delayed first decision, choose a new
observation directory and run from the repository root.

```sh
VERTRA_OBSERVATIONS="$PWD/follow-observations" sh scripts/check_vertra_consensus.sh --follow
```

The [local launcher](follow_station.py) waits for a signal from the
controller after a station has checked its inputs and before it starts
its voting peer. The controller stages launches on one machine so that
round five expires for one responder and the first payment settles in
round six. The wait is outside the station's admission and peer timings.
The launcher rejects `--allow-remote`. Keep using the ordinary
[`station.py`](station.py) commands below on independent hosts.

Before the second payment, the reader verifies the first bundle from
genesis and keeps its local [prefix token](#continue-from-a-checked-prefix).
The same four validators and guards continue at height two. The backup
relay delivers the queued references with the issuer offline. After
delivery, compare the two offline reads in the
[recovery report](#read-the-routed-allowance-comparison).

Use the [funded restart run](README.md#restarting-before-the-first-vote)
to stop station 3 after admission and reopen it under the same guard.
This local exercise owns its child processes. On a new observation
path, `sh scripts/check_vertra_consensus.sh --rejoin` records the
backup retry, three scope rejections over TCP and the two current reports
that trigger catch-up. The independent host procedure below never
requires stopping an operator's live station for this test.

The [reserved prevote exercise](README.md#restarting-after-reserving-a-prevote)
uses a private socket pair to interrupt a local test peer before broadcast.
The ordinary station has no interruption option. For a stopped validator,
the [local commands](../vertra-validator/README.md#checking-one-height-without-a-network)
check the parent and inputs without opening a network listener. Use the
same station home and guard. Both commands take the same lock.

The [one-recipient exercise](README.md#restarting-after-the-first-delivery)
changes the backup relay's TLS leaf between payments on the same local
address. It requires an independently approved replacement and fresh
authorization for the second payment. Retain the original configuration
digest and both leaf fingerprints independently of the reports. Preserve
the previous configuration with its historical delivery records. The script
updates only its temporary roles while stopped. The [local recovery
procedure](BACKUP_INSTALL.md) uses a separate installation approval
digest after the replacement key pair has been staged. It assumes
intact local storage and cooperative stopped writers. Live multi-host
rollout remains untested.

## 1. Prepare tools and private homes

Use a POSIX host with Python 3.9 or newer, OpenSSL, and the repository's
Lean and Rust toolchains. Start each shell at the repository root. The
following builds cover all roles. Mirrors need only Python and OpenSSL.
Both relays and the reading source also need `hcp-relay-keys`. Validators,
the issuer and the reader use that helper, Lean and the proof verifier.
The final wallet check uses `hcp-wallet`.

```sh
umask 077
repo=$(pwd -P)
cons="$repo/runtime/vertra-consensus"
net="$repo/runtime/vertra-network"
export VERTRA_KEYS="$repo/runtime/hcp-relay-keys/target/debug/hcp-relay-keys"
export VERTRA_ZK="$repo/runtime/vertra-zk/target/release/vertra-zk"
wallet="$repo/runtime/hcp-wallet/target/debug/hcp-wallet"

cargo build --locked --manifest-path runtime/hcp-relay-keys/Cargo.toml --target-dir runtime/hcp-relay-keys/target
cargo build --locked --manifest-path runtime/hcp-wallet/Cargo.toml --target-dir runtime/hcp-wallet/target
cargo build --locked --release --manifest-path runtime/vertra-zk/Cargo.toml --target-dir runtime/vertra-zk/target
cd "$repo/lean"
lake build Protocol.Vertra Protocol.Storage.PublicStack.ValidatorChain
run_vertra_ledger() {
  lake env lean --run "$repo/runtime/vertra-validator/Series.lean" "$@"
}
```

Keep the absolute paths and use the `lean/` working directory for all
subsequent Lean and station commands. In additional terminals, repeat the
shell definitions and set the same role, pins and height. Run long-lived
services in their own terminals.

Choose one role per private home. Each host has a local copy of a flat
public exchange directory disjoint from its private home. For the TLS
roles use `v0`, `v1`, `v2`, `v3`, `issuer`, `relay`, `backup`, `mirror-0`,
`mirror-1` and `reader` on the corresponding hosts. The example starts
with validator 0.

```sh
role=v0
home="$HOME/vertra-$role"
exchange="$HOME/vertra-exchange"
python3 -B "$cons/provision.py" init "$home" "$role" "$exchange" --days 1
```

Run `init` once. It requires a new home and unused public identity names.
Choose a certificate lifetime long enough for the exercise. The default is
one day. Each TLS role generates its own key and self-signed certificate.
Validators generate Ed25519 seeds in `node/seed`. The issuer's separate
dispatch key is `issuer.seed`. Keep all these private, including backups.
Only the public certificates `ROLE.pem`, four keys `0.pub` through `3.pub`
and `issuer.pub` leave the homes at this step.

The **spectral source** uses a separate [signing command](observation.py).
It has no TLS endpoint. Initialize its private home once, before anyone
installs the registry.

```sh
home="$HOME/vertra-source"
exchange="$HOME/vertra-exchange"
python3 -B "$cons/observation.py" init "$home" "$exchange"
```

Distribute the public copy of `observation.pub`. Keep `observation.seed`
on this host. The source does not run `provision.py install`. Its signing
key must differ from the issuer key and all four validator keys.

On the issuer, generate one [development proof setup](../vertra-zk/README.md)
or use an existing approved setup. Keep the matching `params.bin` available
to the prover. Transfer only `vk.bin` with the registration files.

```sh
"$VERTRA_ZK" setup "$home/setup"
cp -n "$home/setup/vk.bin" "$exchange/vk.bin"
cmp "$home/setup/vk.bin" "$exchange/vk.bin"
```

## 2. Approve the endpoints and registry

The operator supplies three JSON files in the exchange directory. Replace
these documentation addresses with literal unicast IPv4 addresses that
the receivers can bind and the senders can reach. Use distinct ports for
the payment listener and consensus peer on each validator. Restrict network
access to the intended participants.

**`route.json`** assigns one payment intake endpoint per receiver. Including
`backup` selects the two-relay V2 format.

```json
{
  "relay": "192.0.2.10:8400",
  "backup": "192.0.2.11:8400",
  "v0": "192.0.2.20:8401",
  "v1": "192.0.2.21:8401",
  "v2": "192.0.2.22:8401",
  "v3": "192.0.2.23:8401"
}
```

**`peers.json`** lists the consensus sockets in validator ID order.

```json
[
  {"host": "192.0.2.20", "port": 8500},
  {"host": "192.0.2.21", "port": 8500},
  {"host": "192.0.2.22", "port": 8500},
  {"host": "192.0.2.23", "port": 8500}
]
```

**`mirrors.json`** lists one or two providers in certificate order, beginning
with `mirror-0.pem`.

```json
["192.0.2.30:8600", "192.0.2.31:8600"]
```

Exchange ordinary copies of the public files over an authenticated channel.
Independently confirm each role, certificate fingerprint, signing public
key, verification key and endpoint assignment before installation. No
provisioning command contacts another host or authenticates the exchange
for you. Use the same approved bytes on every host. Run the following on
each TLS role.

```sh
python3 -B "$cons/provision.py" install "$home" "$role" "$exchange"
```

The [installer](provision.py) checks the local identity, copies the required
public files to `trust/` and `registry/` by role and refuses conflicts.
It checks for endpoint collisions across the services visible to each role.
Validators, the reader and the issuer need `registry/observation.pub`,
`registry/vk.bin` and `registry/0.pub` through `registry/3.pub`. Confirm
that the source key is installed on all six before enrollment. Mirrors
receive only the public client certificates needed for object requests
in addition to their own local keys. The first pass can omit the four
possession proofs. Run the following once on each **validator**. Its ID
is the numeric suffix of its role.

```sh
id=${role#v}
run_vertra_ledger enroll "$home/registry" "$id" "$home/node/seed"
cp -n "$home/registry/$id.pop" "$exchange/$id.pop"
cmp "$home/registry/$id.pop" "$exchange/$id.pop"
```

Collect all four public `.pop` files. Distribute them to the four validators,
issuer and reader. Repeat installation on those six hosts, then verify all
proofs and compare the resulting committee pins independently.

```sh
python3 -B "$cons/provision.py" install "$home" "$role" "$exchange"
local_pin=$(run_vertra_ledger pin "$home/registry")
printf '%s\n' "$local_pin"
```

Stop if the pins disagree. Once approved, set `committee=$local_pin` on
those hosts. Give both relays and the spectral source the same 64-character
lowercase hex digest over the authenticated channel and set `committee`
there too. The pin and possession proofs bind the funded series profile,
verification key, source key and roster. Replacing the source requires a
fresh enrollment and trusted pin. TLS pins and issuer authorization come
from the separate trust files.

### Compatibility with a single relay

For a single-relay V1 installation, omit the `backup` role, endpoint and
certificate everywhere. V1 can use a registered spectral source. The
legacy unsigned reading is available only with **no** `observation.pub`
in the approved registry. That profile has its own committee pin. For it,
omit source provisioning and signing and write canonical decimal ticks in
the issuer's inputs directory, for example with
`printf '%s' 100 > "$inputs/ticks"`. A missing or invalid signature cannot
fall back to unsigned ticks under a source-bound pin. V2 provisioning
requires the source key. Changing the route format requires new approved
configuration and newly signed envelopes.

### Initialize local storage

On each validator, issuer and reader initialize a **new** local ledger
once. The manual commands use `$home/store` throughout. The automated
fixture names the issuer's directory `store-0`. Use `genesis` as the first
parent. The digest printed by `init` identifies the empty history index.

```sh
run_vertra_ledger init "$home/store"
height=1
parent=genesis
```

Each validator also needs its own durable guard directory on independently
preserved storage. Set `guard_root` to the provisioned mount, outside the
private home. Create the directory only on first enrollment. Keep its
canonical path fixed across restarts.

```sh
guard="${guard_root:?set the independent guard mount}/$role"
mkdir -m 700 "$guard"
```

### Check the four validators before delivery

Run [preflight](preflight.py) with the station stopped before **each**
height. Use a new report file for each height. Supply public labels for
the host, the signer's storage failure domain and the guard's storage
failure domain. Use the same domain label for stores that roll back
together. Enter an independently justified absolute wall-clock error in
whole milliseconds, rounded up, that covers the entire exercise. The
labels must describe the actual host and storage. Set `host_label`,
`signer_domain`, `guard_domain` and `clock_ms` for each station.

```sh
lake env python3 -B "$cons/preflight.py" "$home" "$committee" "$id" "$guard" \
  --host "$host_label" --failure-domain "$signer_domain" --guard-domain "$guard_domain" \
  --clock-uncertainty-ms "$clock_ms" --allow-remote > "$home/preflight-$height.json"
```

Omit `--allow-remote` on loopback. The fixture uses `loopback`, `local`,
`local` and 1 ms respectively. With remote endpoints, guards sharing the
signer's filesystem device must also share its declared failure domain.
For a separately mounted guard, `--require-distinct-device` requires
different filesystem device IDs and domain labels. Preflight checks
the local certificate and signing identity, Lean's committee pin, both
relay pins, the source key, configured endpoints and any existing signer
state and guard. It performs no network probes. A missing guard for
an active signer, an incomplete update or a mismatched key
requires operator attention before proceeding. Do not recreate a
missing guard to force a pass.

Transfer only the reports to a trusted observer. Set `reports` to its
directory containing `v0/preflight-1.json` through `v3/preflight-1.json`
at height one. Check the independently supplied committee before sending
any payment.

```sh
python3 -B "$cons/measure.py" "$reports" "$committee" "$height" --preflight-only
```

The comparison checks distinct identities and endpoints, the signer
heights and a common digest of installed public files. A signer can
be at the preceding height or already admitted at the requested height.
Keep JSON and PEM bytes identical across installations. With
`--require-separation` it also
requires four declared hosts, four distinct non-loopback peer addresses,
non-loopback intake addresses, eight different storage domain labels
and a different guard device at each validator. This option deliberately
rejects the one-machine exercise. Labels and filesystem device IDs alone
cannot establish physical independence.

## 3. Prepare and mirror the payment

Set `height=1` on all hosts and `parent=genesis` on the issuer, both relays,
the spectral source and all validators.
On the **issuer**, prepare two possible outputs from the same live input.
Use fresh directories for each height. Preserve these exact proof bytes
for retries. Regenerating proofs can change their addresses.

```sh
owner="$home/owner-$height"
inputs="$home/inputs-$height"
run_vertra_ledger prepare "$home/registry" "$committee" "$home/store" "$parent" "$owner"
mkdir "$inputs"
for slot in 1 2
do
  "$VERTRA_ZK" prove "$home/setup/params.bin" "$owner/$slot/witness.bin" \
    "$owner/$slot/public.bin" "$inputs/$slot.proof"
done
cmp "$owner/1/ciphertext.bin" "$owner/2/ciphertext.bin"
cp "$owner/1/ciphertext.bin" "$inputs/cell"
```

### Authenticate the spectral reading

Give the **source** ordinary copies of `cell`, `1.proof` and `2.proof`
in a new `$home/inputs-$height/` on its host. Confirm the intended
committee, height, parent checkpoint and three files before signing.
The following supplies the fixture reading of 100 ticks. Use a canonical
nonnegative decimal integer of at most eight digits with no leading zero
or newline, except that zero itself is written as `0`.

```sh
inputs="$home/inputs-$height"
printf '%s' 100 > "$inputs/ticks"
python3 -B "$cons/observation.py" sign "$home" "$committee" "$height" "$parent" "$inputs"
```

The command replaces the source's `ticks` with a **283-byte binary
record**. A retry of the `sign` command alone verifies the existing record
without replacing it. Keep the original packet. Copy only the signed
`ticks` back into the issuer's matching inputs directory. Never give the
source the issuer's seed, setup secrets or owner witnesses.

The signature binds the spectral profile, epoch, height, committee,
parent checkpoint, cell digest, both proof digests in slot order and
the reading. It authenticates who supplied that reading. The operator
remains responsible for how it was measured. [Spectral V1](../../lean/Axioms/SpectralV1.lean)
accepts 100 through 400 inclusive. Counts 99 and 401 are undetermined.
All other counts are invalid. The V2 `dispatch.py publish` command checks
the signature, input digests and judgment before queueing. Both
`hold observation=Undetermined` and `reject observation=Invalid` give
a nonzero exit. Before the first envelope is queued, the source can
sign a fresh reading for the same proofs. Copy the new signed `ticks`
to the issuer and publish that file on both mirrors. Once queued, a
payment's references are fixed even across expiry.

### Import the four public objects

From the **issuer**, copy the four files in `inputs-$height/` to each
mirror's local `$home/inputs-$height/`. Keep the owner directory and
witnesses off the mirrors. Use regular files with no symbolic or hard
links. On **each mirror** import those four named files. Compare the
printed SHA-256 addresses with the originals.

```sh
inputs="$home/inputs-$height"
python3 -B "$net/objects.py" publish "$home/public" \
  "$inputs/cell" "$inputs/ticks" "$inputs/1.proof" "$inputs/2.proof"
```

Start each mirror at its assigned endpoint. Set `bind` to the corresponding
entry in `mirrors.json`. The order of the six pinned client certificates is
significant. Validators use IDs 0–3, the reader uses 4 and the issuer uses 5.

```sh
t="$home/trust"
python3 -B "$net/objects.py" --bind "$bind" --allow-remote "$home/tls" "$home/public" \
  "$t/v0.pem" "$t/v1.pem" "$t/v2.pem" "$t/v3.pem" "$t/reader.pem" "$t/issuer.pem"
```

Mirrors can stay up across heights. Import additional files from a second
terminal. The [object protocol](../vertra-network/README.md#object-protocol)
serves complete objects up to 1,048,575 bytes. It has no remote upload
operation. The examples use explicit `--allow-remote` for independently
provisioned hosts. Omit that flag for an all-loopback exercise.

## 4. Queue, forward and check a decision

Start a queue on **each relay** using its own home and the same approved
committee, height and parent as the validators. Wait for both to print
`Relay accepting authorized submissions`.

```sh
python3 -Bu "$cons/dispatch.py" queue "$home" "$committee" "$height" "$parent" --allow-remote
```

On each **validator**, run one [station](station.py) for this height.
Use slot 2 at height one and slot 1 at height two to reproduce the example.
The slot is a proposal preference. The two signed quorums decide the result.
Use `--export` on validator 0 to produce the public recovery bundle. Other
validators can omit it.

```sh
id=${role#v}
case "$height" in
  1) slot=2 ;;
  2) slot=1 ;;
esac
lake env python3 -Bu "$cons/station.py" "$home" "$committee" "$height" "$parent" \
  "$id" "$guard" --slot "$slot" --timeout 3 --allow-remote --measure --export
```

Keep `--measure` enabled across restarts to collect a complete trace.
For a controlled delay test, also pass `--delay-ms "$home/delays.json"`.
The file holds four integers in destination ID order, each from 0 through
60,000. For example, `[0,30,10,40]` on validator 0 delays outbound
attempts to validators 1, 2 and 3 by 30, 10 and 40 ms. No other link
waits on the delayed send. These delays apply only to consensus traffic.

The proposer gathers certificates while handling normal traffic. Its
default wait is the smaller of 250 ms and one fifth of the phase timeout.
Use `--gather-ms N` on the station to set a nonnegative integer wait
strictly shorter than `--timeout` in milliseconds. For example,
`--timeout 5 --gather-ms 1500` uses the [missed-proposer test](README.md#after-a-silent-proposer)
settings. Both timers start on local entry. Gathering consumes time
inside the first phase. Each signed vote starts a new phase timer.

Wait for each station's `Accepting payment references` message. On the
**issuer**, submit four signed envelopes. V2 checks the source signature
and input digests locally before sending each envelope unchanged to both
relays. The issuer may go offline after successful publication if a
relay can forward within the validity window.

```sh
python3 -B "$cons/dispatch.py" publish "$home" "$committee" "$height" "$parent" \
  "$inputs" --lifetime 1800 --allow-remote
```

V2 contacts the relays in parallel. Each gets one attempt per recipient
with five seconds per hop, including connection, TLS and acknowledgement.
The command continues after transport errors and reports missing
acknowledgements with a nonzero exit. Each acknowledged copy remains
usable. Restart any unavailable queues and repeat the same `publish`
command. Confirm all eight acknowledgements before testing loss of the
primary.

In a second **relay** terminal, forward one queued envelope for each
recipient. Run the following on a chosen relay. The queue listener can
stop after publication. The forwarding command reopens the durable queue.

```sh
for id in 0 1 2 3
do
  python3 -B "$cons/dispatch.py" forward "$home" "$committee" "$height" "$parent" \
    "$id" --allow-remote
done
```

For the **failover test**, replace that loop with the following sequence.
On the primary relay, forward ID 1 and then take the primary offline.

```sh
python3 -B "$cons/dispatch.py" forward "$home" "$committee" "$height" "$parent" 1 --allow-remote
```

On the backup, use its own home. At height one forward all four IDs. At
height two send only to IDs 1, 2 and 3 at first. The final command repeats
ID 1 to exercise a second retry through the same relay.

```sh
if [ "$height" = 1 ]; then
  python3 -B "$cons/dispatch.py" forward "$home" "$committee" "$height" "$parent" 0 --allow-remote
fi
for id in 1 2 3 1
do
  python3 -B "$cons/dispatch.py" forward "$home" "$committee" "$height" "$parent" \
    "$id" --allow-remote
done
```

At height two, run the following on the backup after the other three
validators decide. Leave at least one decided station online until ID 0
has caught up.

```sh
python3 -B "$cons/dispatch.py" forward "$home" "$committee" "$height" "$parent" 0 --allow-remote
```

The validator accepts either approved TLS leaf. Identical redeliveries
share one queue entry. The [dispatcher](dispatch.py) checks the issuer
signature, committee, epoch, height, parent, recipient, ordered TLS
identities, object addresses and time window. V2 also binds both relay
endpoints, the target intake endpoint and the attempt limit. A hop receipt
acknowledges only the adjacent queue.

The station fetches and checks all four objects. A missing object gives
`hold` and a retry. Repair a mirror by importing the original bytes again.
The station verifies the source signature on the exact pair and hands the
original binary `ticks` file to Lean. The [Lean verifier](../../lean/Protocol/Consensus/Observation.lean)
checks the signed record for each slot. Admission validates both owner
proofs and recomputes the judgment. A held or rejected reading prints
the judgment and stops the station before a vote. For valid candidates,
Lean rechecks the time window before updating the signer. If it expired,
the station waits for a renewal. Only `ready` starts a new round of
voting. Peers exchange signed public messages over ordinary TCP. Three
distinct votes out of four are required for each phase.

**Retries and expiry.** Synchronize clocks. Within the signed window,
rerun the affected `publish` or `forward` command after a lost acknowledgement.
The issuer reuses the stored bytes. A lifetime is 1–3,600 seconds, with an
inclusive issue time and exclusive expiry. After expiry, restart both queues
if needed, rerun `publish` with the same four files, then `forward` to the
waiting validators. A renewal must start at or after the old expiry and
preserve every reference. A changed proof, cell or observation conflicts.
Renewal does not reset a signer's votes, timeout or lock.

V2 permits **four forwarding attempts per relay per recipient** for this
payment. Each relay records an attempt in `queue/*.attempts` before
connecting. A refused connection, interruption or lost acknowledgement
can consume an attempt. Restarts and renewed validity windows keep the
count. If one relay exhausts its allowance, use the other while it has
attempts left. If both exhaust it, stop and investigate delivery. Keep
the attempt records intact. This is a limit enforced by each cooperating
relay's local storage. Single-relay V1 has no such counter.

**Check completion.** Compare the independently verified `checkpoint=`,
`history=` and `state=` values across validators. The final round or signer
subset can differ. Record the agreed checkpoint pin through an independent
channel. A local `receipt-HEIGHT.json` is a report. Reopen the ledger with
the trusted checkpoint to verify it.

```sh
run_vertra_ledger status "$home/registry" "$committee" "$home/store" "$checkpoint"
```

Leave decided stations running while lagging validators catch up. A restart
uses the same station arguments, original parent, private home and guard.
The station can recheck an already committed local decision and resume
relaying it. A reconstructed receipt shows `admission="recovered"` and
`null` timings. Before starting another height, wait for all required
receipts and the export marker `exported-HEIGHT`. Stop the old stations
and queues with SIGTERM. Keep all signer state and local histories.

**Keep the proof files on each validator.** Each precommit uses the
same round's prevote certificate in `node/lock-HEIGHT-ROUND-SLOT.qc`.
A prevote for a different target from the lock needs a certificate
strictly between the two rounds. Its file is
`node/switch-HEIGHT-ROUND-SLOT.qc`, named for the new prevote round.
Keep older files after the lock changes. The replaceable `node/valid-HEIGHT.qc`
cache and exported decision bundle cannot reconstruct these histories.
See [signer recovery](README.md#signer-recovery).

### Optional partition and delayed delivery

Use a fresh development committee for the fault exercise. Before forwarding
the **first** payment, install this test policy locally on every validator.
It divides the four peers into two pairs. It leaves the mirror and
submission connections available so each validator can verify the inputs.

```sh
set_vertra_test_links() {
  tmp=$(mktemp "$home/node/.blocked.XXXXXX") &&
    printf '%s\n' "$1" > "$tmp" &&
    mv "$tmp" "$home/node/blocked.json"
}
case "$role" in
  v0|v1) set_vertra_test_links '[2,3]' ;;
  v2|v3) set_vertra_test_links '[0,1]' ;;
esac
```

After all four peers have logged entry to round 1 or later, check that no
station has published a decision. Heal the split on **every validator**.

```sh
set_vertra_test_links '[]'
```

This policy drops peer updates at the application boundary. It cannot
simulate every network fault. Record the time from starting the heal to
observing the active decisions on one observer's clock. The local
`events-HEIGHT.jsonl` files distinguish entry, proposal, prevote,
precommit, decision and reopening. Compare `round_elapsed_ns` within a
single process and round. A late peer may learn a decision without ever
entering that round. Do not subtract monotonic timestamps across machines.

For the **second** payment leave all links open. Queue all four envelopes
and forward only IDs 1, 2 and 3 initially. After those validators decide,
forward ID 0 while at least one decided peer is still running. Check that
validator 0 records a decision with `"via":"relay"` and reports the same
checkpoint. Here `relay` means another peer sent both quorum certificates.
The submission relay has no vote.

### Compare the observations

Stop the stations after catch-up and export. Copy each station's
`events-HEIGHT.jsonl` and `receipt-HEIGHT.json` next to that height's
preflight file at the observer. Supply the original parent and the
independently approved new checkpoint. A report directory contains
only these operator records. Keep private homes, seeds and guards local.

```sh
python3 -B "$cons/measure.py" "$reports" "$committee" "$height" "$parent" "$checkpoint"
```

Use the same optional `--require-separation` policy here. The comparison
matches each receipt to the committee, parent and digest of the peer's
roster and two admitted targets. It checks the four successor summaries
against one another. Keep the approved pins and use Lean replay to
verify the payment. The report files are unsigned timing observations.
The source-signed spectral record lives in the archived payment.

| Output | Interpretation |
|---|---|
| `peers` | Intake, admission and commit are station durations. The peer clock starts after admission. `action_cost_ns` times individual local operations. A relayed decision can have no local round duration. |
| `links` | Match a first attempt to a verified receipt by sender, destination and SHA-256 of the signed frame. The interval includes injected delay, retries and receiver verification. Attempts without a matching receipt give no duration. The comparison excludes frames repeated across process restarts. |
| `links.by_phase` | A status frame without records counts as a heartbeat. A frame carrying multiple records counts once in each corresponding phase. The phase counts can therefore sum to more than the number of frames. |
| `rounds` | For each decision round, `entered_ids` and `all_entry_skew_ns` include peers that entered and later learned the decision by relay. The narrower `ids` and `entry_skew_ns` cover only peers that assembled the decision from votes. A singleton has zero skew. An empty group has no skew estimate. |

Each two-element timing interval is a lower and upper estimate in
nanoseconds. For a cross-host difference, subtract and add the sum of
the two clock errors and clamp the lower end at zero. A receive earlier
than its send outside those limits fails the comparison. A wall-clock
step inconsistent with the declared error also fails.

For a completely observed round, the report uses the upper entry skew
`S`, the largest local interval from readiness to action `P` and the
largest upper interval from emission to verified acceptance `D`.
It computes `budget_ns = S + 4P + 3D`. A peer may advance from a quorum
certificate without seeing each share individually. In that case the
record can be sufficient for consensus while `budget_ns` is null.
An observed budget does not prove a future deadline or the strict
expiry premise of the [round theorem](../../lean/Protocol/Consensus/RoundProgress.lean).

For an immediately preceding silent turn, [entry.py](entry.py) makes a
separate comparison. It needs the three responders' measured logs,
including their timeout, fresh entry, applied summaries and proposal
backing. Use the [reproduction procedure](README.md#after-a-silent-proposer)
with the actual height, deciding round, slot and clock error. This
comparison charges the gather interval once, separates it from proposal
work and includes the missed turn. It assumes a common tick rate for
local durations. The clock error interval alone cannot bound rate drift.

## 5. Restore and continue

On the **exporting validator**, save a public inventory. The checkpoint
bundle contains `checkpoint.bin`, `history.bucket` and one detached
certificate pair `H.rounds` per height from 1 through the target.

```sh
bundle="$home/bundle-$height"
python3 -B "$cons/bundle.py" index "$bundle" "$height" > "$home/inventory-$height.json"
```

Copy that public bundle to each mirror under the same relative directory
name. Import it locally on each **mirror**. The glob below assumes a clean
export directory containing only the expected certificate files.

```sh
bundle="$home/bundle-$height"
python3 -B "$net/objects.py" publish "$home/public" \
  "$bundle/checkpoint.bin" "$bundle/history.bucket" "$bundle/"*.rounds
```

Send the inventory to the **reader** or **issuer**. Set `checkpoint` to the
independently approved checkpoint digest for the target height. The
inventory helps locate bytes and cannot establish that pin. Use client 4
for the reader or 5 for the issuer. Use a new destination and set `current`
to the local store's current verified checkpoint, or `genesis` if empty.

```sh
case "$role" in
  reader) client=4 ;;
  issuer) client=5 ;;
esac
current=genesis
dest="$home/received-$height"
python3 -B "$cons/bundle.py" fetch "$home" "$client" "$home/inventory-$height.json" \
  "$height" "$checkpoint" "$dest" --allow-remote
run_vertra_ledger restore "$home/registry" "$committee" "$home/store" "$current" "$dest" "$checkpoint"
run_vertra_ledger read "$home/registry" "$committee" "$home/store" "$checkpoint" "$home/cell-$height"
```

The [fetcher](bundle.py) rechecks cached objects and installs a complete
download in the new destination. The [Lean checker](../../lean/Protocol/Storage/PublicStack/ValidatorChain.lean)
replays from funded genesis, verifies the prefix, owner proof, certificate
pair and state at each height, then compares the computed checkpoint.
It also verifies each archived source signature and matches the chosen
proof, cell and preceding checkpoint. The other proof survives as a signed
digest. The reader needs no connection to the source or relays. For
a retry against an already restored store, set `current=$checkpoint` and
reuse the downloaded directory. The `read` output path must be new.

For the second payment, the issuer restores height one with client 5.
Use `parent=$checkpoint` on all participants, change `height` to 2,
prepare fresh inputs, have the source sign a new reading for that height
and parent, publish the four files to both mirrors and repeat preflight
and delivery with `slot=1`. The first decision should have spent ID 0 into
ID 2. The second spends ID 2 into ID 3. A fresh reader can restore the full second
bundle directly from genesis with client 4. To check the teaching bit,
run on that reader after the height-two read.

```sh
printf '1\n' > "$home/teaching-key"
"$wallet" open "$home/teaching-key" "$home/cell-2"
```

### Continue from a checked prefix

A reader that already verified height one can fetch only the new blocks
for height two. Full replay remains the default for a new store.
On the reader and exporting validator set `prior` to the independently
approved height-one checkpoint and `checkpoint` to the height-two pin.
Use the same approved committee throughout.

On the **reader**, while height one is still active, run a full local
replay once and retain the resulting token with the trusted pins.

```sh
token=$(run_vertra_ledger anchor "$home/registry" "$committee" "$home/store" "$prior")
```

The token binds the committee, checkpoint and exact ordered certificate
pairs. Anyone with those bytes can compute it. Trust only the result of
your own successful replay. Keep it out of the export and inventory.
If it is lost, run `anchor` again on the verified prefix or use full recovery.

On the **exporting validator** with height two active, use a new directory.

```sh
suffix="$home/suffix-1-2"
run_vertra_ledger export-suffix "$home/registry" "$committee" "$home/store" \
  "$checkpoint" "$prior" "$suffix"
python3 -B "$cons/bundle.py" index "$suffix" 2 --after-height 1 > "$home/suffix-1-2.json"
```

Copy the inventory to the reader and the export directory to each
**mirror**. On each mirror publish the target checkpoint, full ordered
index, new stacks and certificate pairs for the new heights.

```sh
suffix="$home/suffix-1-2"
python3 -B "$net/objects.py" publish "$home/public" "$suffix/checkpoint.bin" \
  "$suffix/history.index" "$suffix/suffix.bucket" "$suffix/2.rounds"
```

On the **reader**, use the same `--after-height` and a new destination.

```sh
dest="$home/received-1-2"
python3 -B "$cons/bundle.py" fetch "$home" 4 "$home/suffix-1-2.json" 2 \
  "$checkpoint" "$dest" --after-height 1 --allow-remote
run_vertra_ledger restore-suffix "$home/registry" "$committee" "$home/store" \
  "$prior" "$token" "$dest" "$checkpoint"
```

Lean rechecks the active prefix, local objects and retained evidence.
It requires a strict extension of the ordered history, replays the new
blocks from the checked state and compares the target checkpoint before
activating it. The old certificate pairs stay in place.

### Resume a suffix by piece

Use [pieces.py](pieces.py) when a transfer might stop partway through a
file. This example takes a **reader still at height one** directly to
height three. Use it as an alternative to the height-two restore above.
Keep the original height-one `prior` and locally generated `token`. Set
`checkpoint` independently to the approved height-three checkpoint.

On the **exporting validator** with height three active, export once.

```sh
suffix="$home/suffix-1-3"
run_vertra_ledger export-suffix "$home/registry" "$committee" "$home/store" \
  "$checkpoint" "$prior" "$suffix"
```

Copy just that public directory to each **mirror**. It must contain
`checkpoint.bin`, `history.index`, `suffix.bucket`, `2.rounds` and `3.rounds`.
On each mirror run the same command with the target height, prior height
and piece size in bytes, in that order. Use the public directory already
served by [objects.py](../vertra-network/objects.py).

```sh
python3 -B "$cons/pieces.py" index "$home/suffix-1-3" 3 1 1024 "$home/public" \
  > "$home/pieces-1-3.json"
```

This command installs digest-named pieces directly on the mirror. Keep the
inventory outside both directories. After successful indexing, send the
identical inventory to the **reader** without reformatting it. Keep the
reader's token local. Use a new destination under an existing private
directory and client slot 4 with the certificate order above.

To set a persistent allowance, choose a byte limit **before** the first
fetch. A conservative starting amount is the canonical inventory length
plus the sum of its file sizes. Allow extra for repairs and interrupted
attempts. The example uses 32 KiB. Set the limit according to the actual
export and local policy. Omit `--budget` on every attempt for a transfer
without an allowance.

```sh
dest="$home/received-1-3"
limit=32768
python3 -B "$cons/pieces.py" fetch "$home" 4 "$home/pieces-1-3.json" 3 1 \
  "$checkpoint" "$dest" --budget "$limit" --allow-remote
```

Omit `--allow-remote` for loopback. If interrupted before the destination
appears, repeat the same fetch. It rechecks each cached piece under
`$home/recovery/objects` and tries the configured mirrors in order for
missing or corrupt pieces. It checks each reassembled file's digest and
publishes the entire directory with one rename. It refuses to overwrite a
destination. If you missed the fetch result and need to repeat it, select
a new destination and keep the cache.

For a budgeted request, keep the same home, inventory bytes, pins, heights
and allowance across retries. The [local record](budget.py) in
`$home/recovery/piece-budgets/` stores the inventory once and serializes
fetches for this target checkpoint and pair of heights. Changing the
inventory or limit, or dropping the flag, fails even after success.
Different heights or a different target define a separate request.
Keep the records and lock files intact. A copied home, coordinated rollback
or another client outside this procedure can bypass the local policy.

The client charges the inventory length once and reserves the expected
piece length before contacting any mirror on a cache miss. All fallback
mirrors share that reservation. A failed attempt or process interruption
can consume it even when nothing reaches the cache. A corrupt entry costs
another reservation to replace. If the next reservation exceeds the
remaining allowance, the fetch stops before that GET and leaves the
destination unpublished. Previously verified cache entries remain usable.

The JSON result separates `network_bytes` and `cached_bytes` for this
fetch. Their sum is the reassembled `payload_bytes`. A repeated piece can
be a cache hit within the same run. The report lists `metadata_bytes`
separately and excludes failed replies, TLS and framing. With `--budget`,
`budget.spent_bytes` adds the inventory size to all reserved payloads
across processes and `budget.remaining_bytes` reports the balance.
The cap does not bound physical traffic. The returned `index` matches
the ordinary suffix inventory. Only the ledger command can
activate this download. On the **reader**, after a successful fetch, run

```sh
run_vertra_ledger restore-suffix "$home/registry" "$committee" "$home/store" \
  "$prior" "$token" "$dest" "$checkpoint"
```

Piece sizes range from 256 through 65,536 bytes. A transfer allows up to
8,192 piece references and a 512 KiB inventory. Larger pieces can reduce
the inventory size. The [file limits](../vertra-network/README.md#transfer-a-suffix-in-pieces)
still apply to each reconstructed file. Keep private cache and destination
directories separate from the served mirror and the active ledger.

### Read the routed allowance comparison

The `--routed`, `--follow` and `--rejoin` runs compare two readers of the same certified
payments within a run. Inspect `recovery-2.json` in the directory named by
`VERTRA_OBSERVATIONS`. For `--follow` and `--rejoin`, require
`prefix_retained_before_successor` to be true and the first entry of
`rounds` to be 6. The ordinary `--routed` comparison prepares its reader
after the second decision.

Both readers use the same committee and checkpoint pins. One extends the
checked prefix and the other replays from genesis. The checker compares
the exact prevote and precommit certificate bytes at both heights before
activation and again in the restored stores. `certificate_pair_sha256`
lists the digest of each encoded pair in height order. Both reads must
produce the same ciphertext cell and open to wallet bit 1.

The `extension` case tests a damaged cache under
an 11 KiB limit. The separate `reservation_boundary` cases use fresh
private caches, the same checked height-one store, unchanged checkpoint
pins and the reader's original token. Only one loopback mirror is available.

The [test child](routed_recovery.py) exits immediately after reserving
the first piece and before making a connection. Both caches start their
next process empty. With no subsequent loss or failure, the required
allowance is the sum of `metadata_bytes`, `distinct_bytes` and
`forfeited_bytes`. The last term is the reservation lost to the exit.

| Case | Evidence in `reservation_boundary` |
|---|---|
| `short` | One byte below `required_bytes`, the balance is one byte below the last missing piece's length. No provider receives a request for that piece. A fresh retry makes zero provider calls, keeps the same balance and leaves the destination absent. |
| `exact` | At `required_bytes`, the balance reaches zero. Every reconstructed file must match the original repaired download byte for byte. The reader uses this copy for Lean verification after both mirrors stop. |

`prefix_unchanged` covers the download and refusal checks, before the
successful ledger activation. The two cases have separate fixed budgets.
They do not authorize changing the limit on an existing request. The
report describes one controlled local test and carries no prefix token.

### Resolve a lost suffix acknowledgement

If the reader stops during `restore-suffix` or loses its reply, keep the
original committee, prior checkpoint, prior token and expected target.
On the **same reader store**, use the same arguments with `recover-suffix`.
Pass the original download path even if it is no longer available.

```sh
run_vertra_ledger recover-suffix "$home/registry" "$committee" "$home/store" \
  "$prior" "$token" "$dest" "$checkpoint"
```

The [checker](../../lean/Protocol/Storage/PublicStack/ValidatorChain.lean)
reads the active history under the writer lock. It checks the original
prefix, its retained certificate pairs and the token in both success cases.
Compare the returned `checkpoint=`, `history=` and ledger state with the
intended target.

| Result | What happened |
|---|---|
| `recovery=published` | The prior history was active. Lean verified the strict extension from the download and published the target. If the download was lost before publication, fetch the same pinned suffix into a new directory and use that path for recovery. |
| `recovery=already-active` | The target was active. Lean replayed the complete local history from genesis and checked the exact predecessor at its original height. It needed no download and left the pointer and certificates in place. |
| Error | An unrelated tip, equal endpoints, stale token, damaged evidence or failed verification cannot authorize a publication. Stop and inspect the pins, store and available files. |

If the recovery reply itself is lost, repeat `recover-suffix` with the same
pins and token. A plain `restore-suffix` always requires the prior history
to be active. After confirming success, obtain a fresh local token before
the next extension.

```sh
next_token=$(run_vertra_ledger anchor "$home/registry" "$committee" "$home/store" "$checkpoint")
```

Keep the new token with this checkpoint as the next trusted prefix.
The [interruption test](recovery.py) stops a process before the height-two
tip replacement and after the height-three replacement on the same reader.
It checks that a lost reply leaves the active target and its evidence
unchanged during recovery. This covers process interruption with cooperating
writers on one host. Power loss and coordinated storage rollback remain
outside the test.

## Trust and limits

- This example uses a fixed epoch, four equal-weight keys, two candidate
  outputs and public teaching credentials. The setup and wallet opening
  are for reproducibility. They provide no production owner secrecy.
- Keep one live signer per seed. The [rollback guard](../hcp-relay-keys/README.md)
  detects a mismatch between separately retained stores. Coordinated
  rollback, key copying and bypass of the trusted checker remain outside
  that guarantee. A recovered public ledger cannot replace signer state.
- TLS authenticates the pinned leaves on submission and object connections.
  Validators sign their peer traffic separately. Addresses, timing and
  request patterns remain visible. This exercise establishes no anonymity,
  automatic discovery, retention guarantee or public-network availability.
