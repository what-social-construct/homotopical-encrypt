"""Persistent allowance for a pinned suffix. Local cooperating writers only."""

from contextlib import contextmanager
import fcntl
from hashlib import sha256
import json
import os
from pathlib import Path
import stat
from tempfile import TemporaryDirectory

from dispatch import check, digest, store, unique_fields


MAX_BUDGET = (1 << 63) - 1
FORMAT = "VERTRA_PIECE_BUDGET_V1"


def _scope(home, height, after_height, checkpoint):
    check(type(height) is int and type(after_height) is int and 0 < after_height < height <= 4096,
          "invalid budget heights")
    digest(checkpoint)
    root = home / "recovery" / "piece-budgets"
    for path in (root.parent, root):
        check(not os.path.lexists(path) or stat.S_ISDIR(path.lstat().st_mode),
              "expected a local budget directory")
    return root / f"{height}-{after_height}-{checkpoint}"


def _read(path, limit):
    fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW)
    with os.fdopen(fd, "rb") as handle:
        meta = os.fstat(fd)
        check(stat.S_ISREG(meta.st_mode) and meta.st_nlink == 1 and meta.st_size <= limit,
              "invalid piece budget file")
        raw = handle.read(limit + 1)
        check(len(raw) == meta.st_size, "changed piece budget file")
        return raw


def _encode(record):
    # Detect accidental corruption, including edits to otherwise valid counters.
    # An operator who can replace the directory can also roll back the budget.
    body = json.dumps(record, separators=(",", ":"), sort_keys=True).encode()
    return body + b"\n" + sha256(body).hexdigest().encode() + b"\n"


class Allowance:
    def __init__(self, path, raw, limit, reserved=0):
        check(type(limit) is int and 0 < limit <= MAX_BUDGET, "invalid piece budget")
        check(len(raw) <= limit, "piece budget exhausted by inventory")
        check(type(reserved) is int and 0 <= reserved <= limit - len(raw), "invalid piece reservation")
        self.path = path
        self.record = dict(format=FORMAT, request=path.name, inventory_sha256=sha256(raw).hexdigest(),
                           limit_bytes=limit, metadata_bytes=len(raw), reserved_bytes=reserved)

    @classmethod
    def reopen(cls, path, max_metadata):
        check(stat.S_ISDIR(path.lstat().st_mode), "invalid piece budget directory")
        raw = _read(path / "inventory.json", max_metadata)
        data = _read(path / "charges", 1024)
        try:
            record = json.loads(data.partition(b"\n")[0], object_pairs_hook=unique_fields)
        except RecursionError as error:
            raise ValueError("invalid piece budget record") from error
        check(type(record) is dict, "invalid piece budget record")
        result = cls(path, raw, record.get("limit_bytes"), record.get("reserved_bytes"))
        check(data == _encode(result.record), "damaged or misplaced piece budget")
        return result

    def create(self, raw):
        # Both files become visible together. Missing either on restart is fatal.
        with TemporaryDirectory(dir=self.path.parent) as tmp:
            stage = Path(tmp) / "new"
            store(stage / "inventory.json", raw)
            store(stage / "charges", _encode(self.record))
            stage.rename(self.path)
            fd = os.open(self.path.parent, os.O_RDONLY | os.O_DIRECTORY)
            try:
                os.fsync(fd)
            finally:
                os.close(fd)

    def status(self):
        info = {key: self.record[key] for key in
                ("limit_bytes", "metadata_bytes", "reserved_bytes", "inventory_sha256")}
        spent = info["metadata_bytes"] + info["reserved_bytes"]
        return dict(info, spent_bytes=spent, remaining_bytes=info["limit_bytes"] - spent)

    def providers(self, sources, size):
        # objects.obtain only iterates providers after rejecting the cache.
        # Reserve once before the first GET. All mirrors together can return
        # at most one verified answer. Even a complete failure gets no refund.
        check(0 < size <= self.status()["remaining_bytes"], "piece budget exhausted")
        charged = dict(self.record, reserved_bytes=self.record["reserved_bytes"] + size)
        store(self.path / "charges", _encode(charged))
        self.record = charged
        yield from sources


def status(home, height, after_height, checkpoint, max_metadata):
    """A read-only snapshot. Every counter replacement is atomic."""
    return Allowance.reopen(_scope(home, height, after_height, checkpoint), max_metadata).status()


@contextmanager
def transfer(home, height, after_height, checkpoint, raw, limit, max_metadata):
    """Serialize the cache check, reservations and publication for this request."""
    path = _scope(home, height, after_height, checkpoint)
    path.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    fd = os.open(path.with_suffix(".lock"),
                 os.O_CREAT | os.O_RDWR | os.O_NOFOLLOW | os.O_NONBLOCK, 0o600)
    try:
        meta = os.fstat(fd)
        check(stat.S_ISREG(meta.st_mode) and meta.st_nlink == 1, "invalid piece budget lock")
        fcntl.flock(fd, fcntl.LOCK_EX)
        # The persistent lock inode also distinguishes a missing record from
        # a first request. Set the marker after atomic enrollment, before GET.
        marked = os.read(fd, 2)
        check(marked in (b"", b"1"), "invalid piece budget marker")
        check(not marked or os.path.lexists(path), "missing piece budget")
        allowance = None
        if os.path.lexists(path):
            check(limit is not None, "piece budget required for this request")
            allowance = Allowance.reopen(path, max_metadata)
            proposed = Allowance(path, raw, limit, allowance.record["reserved_bytes"])
            check(allowance.record == proposed.record, "piece inventory or budget changed")
        elif limit is not None:
            allowance = Allowance(path, raw, limit)
            allowance.create(raw)
        if allowance is not None and not marked:
            check(os.write(fd, b"1") == 1, "failed to mark piece budget")
            os.fsync(fd)
        yield allowance
    finally:
        os.close(fd)
