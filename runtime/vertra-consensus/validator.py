"""Compatibility imports for consensus users of the standalone validator."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "vertra-validator"))
try:
    from series import Admission, LocalValidator, Rejected, Validator, WindowExpired, station_lock
finally:
    sys.path.pop(0)

__all__ = ["Admission", "LocalValidator", "Rejected", "Validator", "WindowExpired", "station_lock"]
