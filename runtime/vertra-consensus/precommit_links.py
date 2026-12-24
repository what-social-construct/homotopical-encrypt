"""Directed TCP gates shared by the loopback precommit exercises."""

import json
import socket

from dispatch import check, store
import peer


class PrecommitLinks:
    def setup_gates(self, addresses, frames, on_close, filename):
        self.address, self.frames = addresses, frames
        self.links = {}
        self.held = {}
        for i, home in enumerate(self.home):
            ports = []
            for j in peer.PEERS:
                if j == i:
                    ports.append(self.address[i][1])
                    continue
                gate = socket.socket()
                on_close(gate.close)
                gate.bind((peer.HOST, 0))
                gate.listen(32)
                gate.settimeout(5)
                self.links[i, j] = gate
                ports.append(gate.getsockname()[1])
            (home / filename).write_text(json.dumps(ports))

    def hold(self, sender, recipient, name):
        """Drain one exact snapshot from its own link without delivering it."""
        key = sender, recipient, name
        check(key not in self.held, "snapshot already held")
        phase = name.split("-")[0]
        phases = ["propose"] if sender == 1 and phase != "decide" else []
        phases += {"prevote": ["prevote"], "precommit": ["valid", "prevote", "precommit"],
                   "retry": ["valid", "precommit"], "decide": ["decide"]}[phase]
        self.held[key] = self.capture_frame(sender, recipient, phases=phases)

    def capture_frame(self, sender, recipient, **fields):
        """Read a real packet matching the sender's recorded update on this link."""
        sent = self.until(sender, "send", peer=recipient, **fields)
        # Earlier snapshots and retries can still be queued at the gate.
        # Forward one exact packet from this directed link, never a rebuilt one.
        for _ in range(128):
            try:
                with self.links[sender, recipient].accept()[0] as source:
                    source.settimeout(5)
                    with source.makefile("rb") as stream:
                        header = stream.read(4)
                        if not header:
                            continue  # An outbound attempt expired before writing.
                        n = int.from_bytes(header, "big")
                        check(len(header) == 4 and 0 < n <= peer.MAX_FRAME, "wrong frame size")
                        data = stream.read(n)
                        check(len(data) == n and not stream.read(1), "truncated or trailing frame")
            except (ConnectionAbortedError, ConnectionResetError):
                # A queued connection can expire while the station repeats
                # admission. Discard it even if some bytes reached the gate.
                continue
            if peer.digest(data).hex() == sent["frame"]:
                return data
        self.fail("could not isolate signed snapshot")

    def forward_frame(self, recipient, data):
        """TCP closure orders the writes. The caller checks the receiver's own trace."""
        with socket.create_connection(self.address[recipient], timeout=5) as target:
            target.sendall(len(data).to_bytes(4, "big") + data)
            target.shutdown(socket.SHUT_WR)
            self.assertEqual(target.recv(1), b"")

    def deliver(self, sender, recipient, name):
        key = sender, recipient, name
        if key not in self.held:
            self.hold(*key)
        data = self.held.pop(key)
        frame = peer.digest(data).hex()
        store(self.frames / name, data, immutable=True)
        self.forward_frame(recipient, data)
        self.until(recipient, "accept", peer=sender, frame=frame)
        if name == "retry" or name.startswith("precommit-"):
            return self.until(recipient, "precommit_support", peer=sender, frame=frame)
