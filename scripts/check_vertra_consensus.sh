#!/bin/sh
# Vertra consensus. Local tests and replay measurements.
set -eu
repo=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)
case ${VERTRA_OBSERVATIONS-} in
  ""|/*) ;;
  *) export VERTRA_OBSERVATIONS="$PWD/$VERTRA_OBSERVATIONS" ;;
esac
entry=check.py
usage() {
  echo "Usage: $0 [--live | --routed | --follow | --rejoin | --resend | --handoff | --history HEIGHTS NEW_REPORT.json] [existing-development-setup]" >&2
  echo "       $0 --precommit [--staggered | --funded [existing-development-setup]]" >&2
  echo "       $0 {--entry | --catchup | --heal | --stair | --shared} [--funded [existing-development-setup]]" >&2
  echo "       $0 {--continuation | --recovery | --pieces} NEW_REPORT.json [existing-development-setup]" >&2
  exit 2
}
new_report() {
  case "$1" in /*) report=$1 ;; *) report=$PWD/$1 ;; esac
  if [ -e "$report" ] || [ -L "$report" ] || [ ! -d "$(dirname -- "$report")" ]; then
    echo "Use a new report file in an existing directory." >&2
    exit 2
  fi
}
new_observations() {
  export VERTRA_ENTRY_REPORTS="${VERTRA_OBSERVATIONS-}"
  if [ -n "$VERTRA_ENTRY_REPORTS" ] && { [ -e "$VERTRA_ENTRY_REPORTS" ] || [ -L "$VERTRA_ENTRY_REPORTS" ] || [ "$VERTRA_ENTRY_REPORTS" = "${report-}" ]; }; then
    echo "Use a separate new observation directory." >&2
    exit 2
  fi
}
case ${1-} in
  --precommit)
    shift
    new_observations
    if [ "${1-}" = --funded ]; then
      shift
      unset VERTRA_ENTRY_REPORTS
      entry=funded_precommit.py
    else
      entry=precommit.py
      if [ "${1-}" = --staggered ]; then
        shift
        entry=staggered.py
      fi
      [ "$#" -eq 0 ] || usage
      keys="$repo/runtime/hcp-relay-keys"
      cargo build --locked --manifest-path "$keys/Cargo.toml" --target-dir "$keys/target"
      export VERTRA_KEYS="$keys/target/debug/hcp-relay-keys"
      exec python3 -Bu "$repo/runtime/vertra-consensus/$entry"
    fi
    ;;
  --entry|--catchup|--heal|--stair|--shared)
    scenario=$1
    observer="test_${scenario#--}.py"
    case "$scenario" in
      --entry) exercise=test_missed_proposer_gathers_newer_lock ;;
      --catchup) exercise=test_two_misses_jump_and_restart_after_switch ;;
      --heal) exercise=test_heal_after_partition ;;
      --stair) exercise=test_stair_after_partition ;;
      --shared) exercise=test_shared_after_partition ;;
    esac
    shift
    new_observations
    if [ "${1-}" = --funded ]; then
      entry=funded_entry.py
      shift
    else
      [ "$#" -eq 0 ] || usage
      keys="$repo/runtime/hcp-relay-keys"
      cargo build --locked --manifest-path "$keys/Cargo.toml" --target-dir "$keys/target"
      export VERTRA_KEYS="$keys/target/debug/hcp-relay-keys"
      cd "$repo/runtime/vertra-consensus"
      python3 -B "$observer"
      if [ "$scenario" = --shared ]; then
        cd "$repo/lean"
        lake build Protocol.Consensus.RoundCertificate Protocol.Consensus.RoundOpportunity
        exec lake env python3 -Bu ../runtime/vertra-consensus/test_cluster.py --lean-replay "ClusterTest.$exercise"
      fi
      exec python3 -Bu test_cluster.py "ClusterTest.$exercise"
    fi
    ;;
  --history)
    [ "$#" -ge 3 ] || usage
    entry=history.py
    heights=$2
    case "$heights" in ''|*[!0-9]*) usage ;; esac
    [ "$heights" -gt 0 ] || usage
    new_report "$3"
    shift 3
    ;;
  --continuation|--recovery|--pieces)
    [ "$#" -ge 2 ] || usage
    entry=continuation.py
    scenario=$1
    new_report "$2"
    if [ "$scenario" = --pieces ]; then
      entry=piece_run.py
      new_observations
    fi
    shift 2
    ;;
  --live) entry=live.py; shift ;;
  --routed) entry=routed.py; shift ;;
  --follow|--rejoin|--resend|--handoff)
    entry="${1#--}.py"
    new_observations
    # Only the funded driver may create the requested directory. The preparatory
    # cluster tests must each write their own temporary traces.
    unset VERTRA_ENTRY_REPORTS
    shift
    ;;
  --*) usage ;;
esac
case $# in
  0) ;;
  1) set -- "$(CDPATH='' cd -- "$1" && pwd)" ;;
  *) usage ;;
esac
for tool in hcp-wallet hcp-relay-keys; do
  cargo build --locked --manifest-path "$repo/runtime/$tool/Cargo.toml" --target-dir "$repo/runtime/$tool/target"
done
cargo build --locked --release --manifest-path "$repo/runtime/vertra-zk/Cargo.toml" --target-dir "$repo/runtime/vertra-zk/target"
export VERTRA_KEYS="$repo/runtime/hcp-relay-keys/target/debug/hcp-relay-keys"
export VERTRA_ZK="$repo/runtime/vertra-zk/target/release/vertra-zk"
cd "$repo/lean"
if [ "$entry" != check.py ]; then
  lake build Protocol.Vertra Protocol.Storage.PublicStack.ValidatorChain
  if [ "$entry" = history.py ] || [ "$entry" = continuation.py ] || [ "$entry" = funded_entry.py ] || [ "$entry" = piece_run.py ]; then
    if [ "$entry" = funded_entry.py ]; then
      python3 -B "../runtime/vertra-consensus/$observer"
      if [ "$scenario" = --shared ]; then
        python3 -B ../runtime/vertra-consensus/test_funded_entry.py
      fi
    else
      python3 -B ../runtime/vertra-consensus/test_history.py
      if [ "${scenario-}" = --recovery ]; then
        python3 -B ../runtime/vertra-consensus/test_recovery.py
      elif [ "$entry" = piece_run.py ]; then
        python3 -B ../runtime/vertra-consensus/test_pieces.py
        python3 -B ../runtime/vertra-consensus/test_stair.py
        python3 -B ../runtime/vertra-consensus/test_piece_run.py
      fi
    fi
    if [ "$#" -eq 0 ]; then
      scratch=$(mktemp -d)
      trap 'rm -rf -- "$scratch"' EXIT
      set -- "$scratch/setup"
      "$VERTRA_ZK" setup "$1"
    fi
    case "$entry" in
      history.py) set -- "$1" "$report" --heights "$heights" ;;
      piece_run.py) set -- "$1" "$report" ;;
      continuation.py)
        set -- "$1" "$report"
        if [ "$scenario" = --recovery ]; then set -- "$@" --recovery; fi ;;
      funded_entry.py) if [ "$scenario" != --entry ]; then set -- "$1" "$scenario"; fi ;;
    esac
    lake env python3 -Bu "../runtime/vertra-consensus/$entry" "$@"
    exit
  fi
  python3 -B ../runtime/vertra-consensus/test_peer.py
  python3 -B ../runtime/vertra-network/test_objects.py
  if [ "$entry" = routed.py ] || [ "$entry" = follow.py ] || [ "$entry" = rejoin.py ] || [ "$entry" = resend.py ] || [ "$entry" = handoff.py ] || [ "$entry" = funded_precommit.py ]; then
    lake env lean --run ../runtime/vertra-consensus/CheckpointLimits.lean
    lake env python3 -B ../runtime/vertra-consensus/test_journal.py --lean-replay
    python3 -B ../runtime/vertra-consensus/test_observation.py
    python3 -B ../runtime/vertra-consensus/test_provision.py
    python3 -B ../runtime/vertra-consensus/test_preflight.py
    python3 -B ../runtime/vertra-consensus/test_measure.py
    python3 -B ../runtime/vertra-consensus/test_entry.py
    python3 -B ../runtime/vertra-consensus/test_catchup.py
    python3 -B ../runtime/vertra-consensus/test_heal.py
    python3 -B ../runtime/vertra-consensus/test_stair.py
    python3 -B ../runtime/vertra-consensus/test_shared.py
    python3 -B ../runtime/vertra-consensus/test_funded_entry.py
    python3 -B ../runtime/vertra-consensus/test_pieces.py
    python3 -B ../runtime/vertra-consensus/test_routed_recovery.py
    python3 -B ../runtime/vertra-consensus/test_stale.py
    python3 -B ../runtime/vertra-consensus/test_stale_transport.py
    python3 -B ../runtime/vertra-consensus/test_follow.py
    python3 -B ../runtime/vertra-consensus/test_rejoin_trace.py
    python3 -B ../runtime/vertra-consensus/test_rejoin.py
    python3 -B ../runtime/vertra-consensus/test_resend_trace.py
    python3 -B ../runtime/vertra-consensus/test_resend_report.py
    python3 -B ../runtime/vertra-consensus/test_rotation.py
    python3 -B ../runtime/vertra-consensus/test_handoff.py
    python3 -B ../runtime/vertra-consensus/test_precommit.py
    python3 -B ../runtime/vertra-consensus/test_precommit_transport.py
    python3 -B ../runtime/vertra-consensus/test_reservation_gate.py
    python3 -B ../runtime/vertra-validator/test_series.py
    python3 -B ../runtime/vertra-consensus/test_piece_run.py
    python3 -B ../runtime/vertra-consensus/test_recovery.py
    python3 -B ../runtime/vertra-consensus/test_history.py
    python3 -B ../runtime/vertra-consensus/test_station.py
    python3 -B ../runtime/vertra-consensus/test_bundle.py
    python3 -B ../runtime/vertra-consensus/test_dispatch.py
    python3 -B ../runtime/vertra-network/test_submission.py
    python3 -B ../runtime/vertra-consensus/test_cluster.py
  fi
else
  lake build Protocol.Vertra Protocol.Storage.PublicStack.RoundChain
fi
lake env python3 -Bu "../runtime/vertra-consensus/$entry" "$repo/runtime/hcp-wallet/target/debug/hcp-wallet" "$@"
