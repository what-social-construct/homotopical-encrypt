"""Real mTLS hops for a publisher, one or two approved relays and a validator."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import socket
from tempfile import TemporaryDirectory
from threading import Event
import unittest
from unittest.mock import Mock, patch

from network import (HOST, MAX_PACKET, FrameReader, Link, listen, parse_endpoint,
                     read_exact, read_frame, validate_endpoint)
from submission import ACK, MAX_SUBMISSION, SUBMIT, receive, send
from test_objects import certificate, frame, tls_identity


def endpoint(listener, keys):
    listener.settimeout(5)
    return (*listener.getsockname(), certificate(keys))


class SubmissionTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        root = TemporaryDirectory()
        cls.addClassCleanup(root.cleanup)
        cls.publisher, cls.relay, cls.validator, cls.backup = [
            tls_identity(Path(root.name) / name) for name in ("publisher", "relay", "validator", "backup")
        ]

    def test_only_the_two_provisioned_client_leaves_can_deliver(self):
        accepted = []
        with listen() as server, ThreadPoolExecutor(1) as pool:
            target = endpoint(server, self.validator)
            for client in (self.backup, self.publisher, self.relay):
                pending = pool.submit(receive, server, self.validator, certificate(self.relay),
                                      accepted.append, alternate_sender=certificate(self.backup))
                if client == self.publisher:
                    with self.assertRaises((OSError, EOFError)):
                        send(target, client, b"wrong role")
                    with self.assertRaises(OSError):
                        pending.result(timeout=5)
                else:
                    send(target, client, client.name.encode())
                    pending.result(timeout=5)
        self.assertEqual(accepted, [b"backup", b"relay"])

    def test_second_pin_cannot_redirect_a_client_or_repeat_an_identity(self):
        link = Link(6000, certificate(self.relay), certificate(self.validator))
        for duplicate in (self.relay, self.validator):
            with self.assertRaises(ValueError):
                link.wrap(None, self.validator, server=True, alternate_sender=certificate(duplicate))
        with self.assertRaises(ValueError):
            link.wrap(None, self.relay, server=False, alternate_sender=certificate(self.backup))

    def test_two_pinned_hops_acknowledge_only_after_acceptance(self):
        data = b"opaque signed message\x00" + bytes(51)
        accepted = []
        entered, release = Event(), Event()

        def validate(payload):
            entered.set()
            self.assertTrue(release.wait(5))
            accepted.append(payload)

        with listen() as relay, listen() as validator, ThreadPoolExecutor(3) as pool:
            first, second = endpoint(relay, self.relay), endpoint(validator, self.validator)
            downstream = pool.submit(receive, validator, self.validator, certificate(self.relay),
                                     validate, max_bytes=len(data))
            upstream = pool.submit(receive, relay, self.relay, certificate(self.publisher),
                                   lambda payload: send(second, self.relay, payload))
            sender = pool.submit(send, first, self.publisher, data)
            try:
                self.assertTrue(entered.wait(5))
                self.assertFalse(sender.done())
                self.assertFalse(upstream.done())
            finally:
                release.set()
            for pending in (downstream, upstream, sender):
                self.assertIsNone(pending.result(timeout=5))
        self.assertEqual(accepted, [data])

    def test_downstream_rejection_propagates_and_listener_can_retry(self):
        def reject(_):
            raise ValueError("wrong signed destination")

        with listen() as relay, listen() as validator, ThreadPoolExecutor(2) as pool:
            first, second = endpoint(relay, self.relay), endpoint(validator, self.validator)
            downstream = pool.submit(receive, validator, self.validator, certificate(self.relay), reject)
            upstream = pool.submit(receive, relay, self.relay, certificate(self.publisher),
                                   lambda payload: send(second, self.relay, payload))
            with self.assertRaises((EOFError, OSError)):
                send(first, self.publisher, b"wrong")
            with self.assertRaisesRegex(ValueError, "wrong signed destination"):
                downstream.result(timeout=5)
            with self.assertRaises((EOFError, OSError)):
                upstream.result(timeout=5)
            accepted = []
            retry = pool.submit(receive, relay, self.relay, certificate(self.publisher), accepted.append)
            send(first, self.publisher, bytes(MAX_SUBMISSION))
            retry.result(timeout=5)
            self.assertEqual(accepted, [bytes(MAX_SUBMISSION)])

    def test_wrong_client_and_server_pins_prevent_delivery(self):
        accept = Mock()
        with listen() as relay, ThreadPoolExecutor(1) as pool:
            for client, server in [(self.validator, self.relay), (self.publisher, self.validator)]:
                with self.subTest(client=client.name, server=server.name):
                    target = endpoint(relay, server)
                    pending = pool.submit(receive, relay, self.relay, certificate(self.publisher), accept)
                    with self.assertRaises((OSError, EOFError)):
                        send(target, client, b"message")
                    with self.assertRaises(OSError):
                        pending.result(timeout=5)
        accept.assert_not_called()

    def test_fixed_endpoint_can_restart_after_accepting_a_submission(self):
        accepted = []
        port = 0
        for _ in range(2):
            with listen(port) as relay, ThreadPoolExecutor(1) as pool:
                target = endpoint(relay, self.relay)
                port = target[1]
                with self.assertRaises(OSError):
                    listen(port)
                pending = pool.submit(receive, relay, self.relay, certificate(self.publisher),
                                      accepted.append)
                send(target, self.publisher, b"exact retry")
                pending.result(timeout=5)
        self.assertEqual(accepted, [b"exact retry"] * 2)

    def test_frames_rejected_before_callback_or_oversized_allocation(self):
        accept = Mock()
        with listen() as relay, ThreadPoolExecutor(1) as pool:
            host, port, pem = endpoint(relay, self.relay)
            link = Link(port, certificate(self.publisher), pem)
            for raw_bytes, error in [
                (frame(b""), ValueError),
                (frame(SUBMIT), ValueError),
                (frame(b"!" + SUBMIT[1:] + b"x"), ValueError),
                ((len(SUBMIT) + 9).to_bytes(4, "big"), ValueError),
                ((MAX_PACKET + 1).to_bytes(4, "big"), ValueError),
                (frame(SUBMIT + b"x")[:3], EOFError),
                (frame(SUBMIT + b"x")[:-1], EOFError),
            ]:
                with self.subTest(raw_bytes=raw_bytes):
                    pending = pool.submit(receive, relay, self.relay, certificate(self.publisher),
                                          accept, max_bytes=8)
                    with socket.create_connection((host, port), timeout=5) as raw:
                        with link.wrap(raw, self.publisher, server=False) as stream:
                            stream.sendall(raw_bytes)
                            if error is ValueError:
                                # An invalid size must fail even if the client never sends the body.
                                with self.assertRaises(error):
                                    pending.result(timeout=3)
                    if error is EOFError:
                        with self.assertRaises(error):
                            pending.result(timeout=3)
        accept.assert_not_called()

    def test_wrong_or_incomplete_acknowledgement_fails(self):
        def reply(listener, link, ack):
            raw, _ = listener.accept()
            with raw, link.wrap(raw, self.relay, server=True) as stream:
                self.assertEqual(read_frame(stream), SUBMIT + b"message")
                stream.sendall(ack)

        with listen() as relay, ThreadPoolExecutor(1) as pool:
            target = endpoint(relay, self.relay)
            link = Link(target[1], certificate(self.publisher), target[2])
            for ack, error in [(ACK + bytes(32), ValueError), (ACK + bytes(31), EOFError)]:
                pending = pool.submit(reply, relay, link, ack)
                with self.assertRaises(error):
                    send(target, self.publisher, b"message")
                pending.result(timeout=5)

    def test_invalid_outgoing_lengths_never_connect(self):
        with patch("submission.socket.create_connection") as connect:
            for data in (b"", bytes(MAX_SUBMISSION + 1)):
                with self.assertRaises(ValueError):
                    send((HOST, 1234, certificate(self.relay)), self.publisher, data)
            for timeout in (True, 0, -1, float("inf"), float("nan")):
                with self.assertRaises(ValueError):
                    send((HOST, 1234, certificate(self.relay)), self.publisher, b"x", timeout=timeout)
            connect.assert_not_called()

    def test_queue_deadline_is_shared_across_the_whole_send(self):
        with patch("submission.socket.create_connection") as connect, patch.object(Link, "wrap") as wrap:
            with patch("submission.monotonic", side_effect=[0, 1, 2, 3, 5]):
                with self.assertRaisesRegex(socket.timeout, "submission timed out"):
                    send((HOST, 1234, certificate(self.relay)), self.publisher, b"data", timeout=5)
            connect.assert_called_once_with((HOST, 1234), timeout=4)
            self.assertEqual(wrap.call_args.kwargs["timeout"], 3)
            stream = wrap.return_value.__enter__.return_value
            stream.settimeout.assert_called_once_with(2)
            stream.sendall.assert_called_once()
            stream.recv_into.assert_not_called()


class EndpointTest(unittest.TestCase):
    def test_strict_ipv4_literal_and_explicit_remote_opt_in(self):
        self.assertEqual(parse_endpoint("127.0.0.1:443"), (HOST, 443))
        with self.assertRaisesRegex(ValueError, "--allow-remote"):
            parse_endpoint("192.0.2.1:1234")
        self.assertEqual(parse_endpoint("192.0.2.1:1234", allow_remote=True), ("192.0.2.1", 1234))
        for host in ("localhost", "127.1", "2130706433", "::1", "0.0.0.0", "0.1.1.1",
                     "127.000.0.1", "224.0.0.1", "240.1.1.1", "255.255.255.255", "1.2.3.4 "):
            with self.subTest(host=host), self.assertRaises(ValueError):
                parse_endpoint(f"{host}:80", allow_remote=True)
        for port in ("", "0", "012", "+1", "65536", "1:2", "55 ", "４４３"):
            with self.subTest(port=port), self.assertRaises(ValueError):
                parse_endpoint(f"{HOST}:{port}")
        for port in (0, True, "1234", 1.0, -1, 65536):
            with self.assertRaises(ValueError):
                validate_endpoint(HOST, port)

    def test_partial_progress_does_not_restart_frame_deadline(self):
        stream = Mock()
        stream.recv_into.return_value = 1
        with patch("network.monotonic", side_effect=[0, 1, 4, 6]):
            reader = FrameReader(stream, timeout=5)
            with self.assertRaises(socket.timeout):
                read_exact(reader, 3)
        self.assertEqual(stream.recv_into.call_count, 2)


if __name__ == "__main__":
    unittest.main()
