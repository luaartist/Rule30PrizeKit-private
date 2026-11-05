#!/usr/bin/env python3
from __future__ import annotations

import json
import unittest
from decimal import Decimal

from earth_time_reference import (
    ANGULAR_BINS,
    REFERENCE_VALUES,
    CivilDayState,
    EarthTimeCheckpoint,
    angular_bin,
    civil_days_in_year,
    days_before_gregorian_year,
    gregorian_cycle_invariant,
    is_gregorian_leap_year,
    new_checkpoint,
    payload_hash,
    phase_degrees,
    serial_civil_day,
)


class EarthTimeReferenceTests(unittest.TestCase):
    def test_gregorian_leap_rule(self):
        self.assertFalse(is_gregorian_leap_year(1900))
        self.assertTrue(is_gregorian_leap_year(2000))
        self.assertTrue(is_gregorian_leap_year(2024))
        self.assertFalse(is_gregorian_leap_year(2100))

    def test_365_is_common_year_not_global_time_maximum(self):
        self.assertEqual(civil_days_in_year(2023), 365)
        self.assertEqual(civil_days_in_year(2024), 366)
        self.assertEqual(CivilDayState(2023, 365).next_day(), CivilDayState(2024, 1))
        self.assertEqual(CivilDayState(2024, 365).next_day(), CivilDayState(2024, 366))

    def test_400_year_cycle_has_146097_days(self):
        self.assertTrue(gregorian_cycle_invariant(2000))
        self.assertEqual(sum(civil_days_in_year(year) for year in range(2000, 2400)), 146_097)
        self.assertEqual(Decimal(146_097) / Decimal(400), Decimal("365.2425"))

    def test_360_bins_are_angular_not_calendar_days(self):
        self.assertEqual(ANGULAR_BINS, 360)
        self.assertEqual(angular_bin(0, 365), 0)
        self.assertEqual(angular_bin(364, 365), 359)
        self.assertNotEqual(ANGULAR_BINS, civil_days_in_year(2023))

    def test_measured_tropical_period_never_silently_becomes_365(self):
        period = Decimal(REFERENCE_VALUES["nasa_earth_fact_sheet"]["tropical_orbit_days"])
        angle_at_365 = phase_degrees(365, period)
        self.assertGreater(angle_at_365, Decimal(359))
        self.assertLess(angle_at_365, Decimal(360))
        self.assertEqual(phase_degrees(period, period), Decimal(0))

    def test_checkpoint_second_rollover_preserves_valid_state(self):
        checkpoint = EarthTimeCheckpoint(CivilDayState(2023, 365), 86_399, 123, payload_hash(REFERENCE_VALUES))
        next_state = checkpoint.step_si_second()
        self.assertEqual(next_state.civil_day, CivilDayState(2024, 1))
        self.assertEqual(next_state.si_second_of_day, 0)
        self.assertEqual(next_state.elapsed_si_seconds, 124)

    def test_leap_day_second_rollover(self):
        checkpoint = EarthTimeCheckpoint(CivilDayState(2024, 365), 86_399, 0, payload_hash(REFERENCE_VALUES))
        self.assertEqual(checkpoint.step_si_second().civil_day, CivilDayState(2024, 366))

    def test_portable_checkpoint_round_trip(self):
        checkpoint = new_checkpoint(2024, 60)
        snapshot = checkpoint.snapshot()
        encoded = json.dumps(snapshot, sort_keys=True)
        restored = EarthTimeCheckpoint.restore(json.loads(encoded))
        self.assertEqual(restored, checkpoint)

    def test_checkpoint_checksum_detects_unrecomputed_change(self):
        snapshot = new_checkpoint().snapshot()
        snapshot["elapsed_si_seconds"] = 1
        with self.assertRaisesRegex(ValueError, "payload hash mismatch"):
            EarthTimeCheckpoint.restore(snapshot)

    def test_reference_change_invalidates_checkpoint(self):
        snapshot = new_checkpoint().snapshot()
        snapshot["reference_digest"] = "0" * 64
        body = {key: value for key, value in snapshot.items() if key != "payload_sha256"}
        snapshot["payload_sha256"] = payload_hash(body)
        with self.assertRaisesRegex(ValueError, "reference model digest mismatch"):
            EarthTimeCheckpoint.restore(snapshot)

    def test_natural_step_induction_prefix(self):
        state = new_checkpoint(2023, 365)
        for expected in range(100_001):
            state.validate()
            self.assertEqual(state.elapsed_si_seconds, expected)
            if expected < 100_000:
                state = state.step_si_second()

    def test_terminal_leap_day_rollover(self):
        checkpoint = EarthTimeCheckpoint(CivilDayState(2024, 366), 86_399, 0, payload_hash(REFERENCE_VALUES))
        next_state = checkpoint.step_si_second()
        self.assertEqual(next_state.civil_day, CivilDayState(2025, 1))
        self.assertEqual(next_state.si_second_of_day, 0)

    def test_negative_and_nonfinite_phase_inputs_are_rejected(self):
        for elapsed, period in ((-1, 365), (True, 365), (1, False), ("not-a-number", 365), ("NaN", 365), ("Infinity", 365), (1, "Infinity"), (1, 0)):
            with self.subTest(elapsed=elapsed, period=period):
                with self.assertRaises(ValueError):
                    phase_degrees(elapsed, period)

    def test_recomputed_checksum_is_not_authentication(self):
        snapshot = new_checkpoint().snapshot()
        snapshot["elapsed_si_seconds"] = 999
        body = {key: value for key, value in snapshot.items() if key != "payload_sha256"}
        snapshot["payload_sha256"] = payload_hash(body)
        self.assertEqual(EarthTimeCheckpoint.restore(snapshot).elapsed_si_seconds, 999)

    def test_malformed_checkpoint_types_are_rejected(self):
        snapshot = new_checkpoint().snapshot()
        snapshot["si_second_of_day"] = "0"
        body = {key: value for key, value in snapshot.items() if key != "payload_sha256"}
        snapshot["payload_sha256"] = payload_hash(body)
        with self.assertRaises(ValueError):
            EarthTimeCheckpoint.restore(snapshot)

    def test_serial_day_homomorphism_complete_400_year_cycle(self):
        state = CivilDayState(2000, 1)
        for _ in range(146_097):
            next_state = state.next_day()
            self.assertEqual(serial_civil_day(next_state), serial_civil_day(state) + 1)
            state = next_state
        self.assertEqual(state, CivilDayState(2400, 1))
        self.assertEqual(days_before_gregorian_year(2401) - days_before_gregorian_year(2001), 146_097)


if __name__ == "__main__":
    unittest.main(verbosity=2)
