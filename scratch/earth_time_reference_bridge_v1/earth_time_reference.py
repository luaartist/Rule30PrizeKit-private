"""Evidence-disciplined Earth-time reference model.

This module separates:
1. SI/civil standards,
2. measured Earth rotation/orbit reference values,
3. angular coordinate conventions, and
4. induction over unbounded natural-number steps.

It does not claim that a calendar convention proves the physical existence of time.
"""
from __future__ import annotations

import hashlib
import json
from dataclasses import asdict, dataclass
from decimal import Decimal, InvalidOperation, ROUND_FLOOR, getcontext
from typing import Any

getcontext().prec = 40
SCHEMA = "earth-time-reference-v1"
SI_SECONDS_PER_NOMINAL_CIVIL_DAY = 86_400
FULL_TURN_DEGREES = Decimal(360)
ANGULAR_BINS = 360

REFERENCE_VALUES = {
    "si_second": {
        "kind": "defined_standard",
        "value": "9192631770",
        "description": "fixed caesium-133 transition frequency in Hz = s^-1",
        "source": "https://bipm.org/en/si-base-units/second",
    },
    "nominal_civil_day": {
        "kind": "unit_convention",
        "si_seconds": SI_SECONDS_PER_NOMINAL_CIVIL_DAY,
        "description": "24 hours of 60 minutes of 60 SI seconds",
    },
    "nasa_earth_fact_sheet": {
        "kind": "reported_measured_reference",
        "sidereal_rotation_hours": "23.9345",
        "length_of_day_hours": "24.0000",
        "sidereal_orbit_days": "365.256",
        "tropical_orbit_days": "365.242",
        "source": "https://nssdc.gsfc.nasa.gov/planetary/factsheet/earthfact.html",
        "last_updated": "2024-11-15",
    },
    "gregorian_calendar": {
        "kind": "civil_calendar_rule",
        "days_per_400_years": 146_097,
        "mean_days_per_year": "365.2425",
        "source": "https://aa.usno.navy.mil/faq/leap_years",
    },
    "angular_coordinate": {
        "kind": "mathematical_convention",
        "full_turn_degrees": 360,
        "bins": ANGULAR_BINS,
        "description": "coordinate partition; not a measured day/year count",
    },
}


def canonical_bytes(value: Any) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")


def payload_hash(value: Any) -> str:
    return hashlib.sha256(canonical_bytes(value)).hexdigest()


def is_gregorian_leap_year(year: int) -> bool:
    if isinstance(year, bool) or not isinstance(year, int) or year < 1:
        raise ValueError("Gregorian year must be a positive integer")
    return year % 4 == 0 and (year % 100 != 0 or year % 400 == 0)


def civil_days_in_year(year: int) -> int:
    return 366 if is_gregorian_leap_year(year) else 365


def days_before_gregorian_year(year: int) -> int:
    """Exact proleptic-Gregorian count before January 1 of a positive year."""
    if isinstance(year, bool) or not isinstance(year, int) or year < 1:
        raise ValueError("Gregorian year must be a positive integer")
    y = year - 1
    return 365 * y + y // 4 - y // 100 + y // 400


@dataclass(frozen=True)
class CivilDayState:
    """A civil-calendar label, not an assertion about an absolute physical clock."""
    year: int
    day_ordinal: int  # one-based: 1..365 or 1..366

    def validate(self) -> None:
        if isinstance(self.day_ordinal, bool) or not isinstance(self.day_ordinal, int):
            raise ValueError("day ordinal must be an integer")
        if not 1 <= self.day_ordinal <= civil_days_in_year(self.year):
            raise ValueError("day ordinal is outside its Gregorian year")

    def next_day(self) -> "CivilDayState":
        self.validate()
        if self.day_ordinal < civil_days_in_year(self.year):
            result = CivilDayState(self.year, self.day_ordinal + 1)
        else:
            result = CivilDayState(self.year + 1, 1)
        result.validate()
        return result

    def advance(self, natural_days: int) -> "CivilDayState":
        if isinstance(natural_days, bool) or not isinstance(natural_days, int) or natural_days < 0:
            raise ValueError("advance count must be a natural number")
        state = self
        for _ in range(natural_days):
            state = state.next_day()
        return state


def serial_civil_day(state: CivilDayState) -> int:
    """Zero-based serial nominal civil day from Gregorian year 1, day 1."""
    state.validate()
    return days_before_gregorian_year(state.year) + state.day_ordinal - 1


@dataclass(frozen=True)
class EarthTimeCheckpoint:
    """Portable civil label plus elapsed SI-second count and reference provenance."""
    civil_day: CivilDayState
    si_second_of_day: int
    elapsed_si_seconds: int
    reference_digest: str

    def validate(self) -> None:
        self.civil_day.validate()
        for name, value in (("si_second_of_day", self.si_second_of_day), ("elapsed_si_seconds", self.elapsed_si_seconds)):
            if isinstance(value, bool) or not isinstance(value, int) or value < 0:
                raise ValueError(f"{name} must be a natural number")
        if self.si_second_of_day >= SI_SECONDS_PER_NOMINAL_CIVIL_DAY:
            raise ValueError("second-of-day is outside the nominal civil day")
        if self.reference_digest != payload_hash(REFERENCE_VALUES):
            raise ValueError("reference model digest mismatch")

    def step_si_second(self) -> "EarthTimeCheckpoint":
        self.validate()
        second = self.si_second_of_day + 1
        day = self.civil_day
        if second == SI_SECONDS_PER_NOMINAL_CIVIL_DAY:
            second = 0
            day = day.next_day()
        result = EarthTimeCheckpoint(day, second, self.elapsed_si_seconds + 1, self.reference_digest)
        result.validate()
        return result

    def snapshot(self) -> dict[str, Any]:
        self.validate()
        body = {
            "schema": SCHEMA,
            "civil_day": asdict(self.civil_day),
            "si_second_of_day": self.si_second_of_day,
            "elapsed_si_seconds": self.elapsed_si_seconds,
            "reference_digest": self.reference_digest,
        }
        return body | {"payload_sha256": payload_hash(body)}

    @classmethod
    def restore(cls, snapshot: dict[str, Any]) -> "EarthTimeCheckpoint":
        allowed = {"schema", "civil_day", "si_second_of_day", "elapsed_si_seconds", "reference_digest", "payload_sha256"}
        if set(snapshot) != allowed or snapshot.get("schema") != SCHEMA:
            raise ValueError("unsupported or malformed checkpoint schema")
        body = {key: snapshot[key] for key in allowed if key != "payload_sha256"}
        if payload_hash(body) != snapshot["payload_sha256"]:
            raise ValueError("checkpoint payload hash mismatch")
        if set(body["civil_day"]) != {"year", "day_ordinal"}:
            raise ValueError("malformed civil-day state")
        result = cls(CivilDayState(**body["civil_day"]), body["si_second_of_day"], body["elapsed_si_seconds"], body["reference_digest"])
        result.validate()
        return result


def new_checkpoint(year: int = 2000, day_ordinal: int = 1) -> EarthTimeCheckpoint:
    result = EarthTimeCheckpoint(CivilDayState(year, day_ordinal), 0, 0, payload_hash(REFERENCE_VALUES))
    result.validate()
    return result


def phase_degrees(elapsed_nominal_days: Decimal | int | str, period_nominal_days: Decimal | int | str) -> Decimal:
    """Map an explicitly supplied period to a 360-degree phase coordinate."""
    if isinstance(elapsed_nominal_days, bool) or isinstance(period_nominal_days, bool):
        raise ValueError("elapsed and period must be numeric, not Boolean")
    try:
        elapsed = Decimal(elapsed_nominal_days)
        period = Decimal(period_nominal_days)
    except (InvalidOperation, ValueError, TypeError) as error:
        raise ValueError("elapsed and period must be valid decimal numbers") from error
    if not elapsed.is_finite() or not period.is_finite():
        raise ValueError("elapsed and period must be finite")
    if elapsed < 0:
        raise ValueError("elapsed nominal days must be nonnegative")
    if period <= 0:
        raise ValueError("period must be positive")
    return (elapsed % period) * FULL_TURN_DEGREES / period


def angular_bin(elapsed_nominal_days: Decimal | int | str, period_nominal_days: Decimal | int | str) -> int:
    angle = phase_degrees(elapsed_nominal_days, period_nominal_days)
    return int(angle.to_integral_value(rounding=ROUND_FLOOR)) % ANGULAR_BINS


def gregorian_cycle_invariant(start_year: int) -> bool:
    """Finite executable check of a 400-year calendar cycle, not an infinite theorem."""
    if start_year % 400 != 0 or start_year < 1:
        raise ValueError("start year must begin a positive Gregorian 400-year block")
    state = CivilDayState(start_year, 1)
    for _ in range(146_097):
        state.validate()
        state = state.next_day()
    return state == CivilDayState(start_year + 400, 1)
