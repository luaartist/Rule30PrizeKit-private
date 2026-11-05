# Exploratory 729 / 728 research note

Status: hypotheses and bounded computation, not a field identification or proof of actual-center periodicity.

The certified periodic-control recurrence has a 728-cycle. Independent exact orbit enumeration found one additional transient state, for 729 distinct visited states before repetition. The extra state is indexed at depth zero, but is not the all-zero pair: its first 14-bit vector is zero and its second vector is the nonzero prescribed trace. The all-zero pair is a separate fixed point and is not visited on this orbit.

Two distinct constructions must remain separate: (1) transient plus cycle, with 729 visited states; (2) adjoining the all-zero fixed point to the cycle, making another invariant set of 729 states. Their transition graphs differ. A finite-field or six-trit interpretation requires operations and a compatible encoding, not merely matching cardinalities.

The actual Rule 30 center was checked at 64 non-overlapping 728-step blocks. Nearby lags 727, 729, and 736 were compared over the same 46,592 starting positions. These bounded diagnostics do not establish or rule out all kinds of resonance. No hypothesis was changed after viewing the output.

{
  "blocks": 64,
  "first_eight_blocks": [
    {
      "block": 0,
      "start_t": 0,
      "end_t_inclusive": 727,
      "black": 354,
      "white": 374,
      "block_discrepancy": -20
    },
    {
      "block": 1,
      "start_t": 728,
      "end_t_inclusive": 1455,
      "black": 337,
      "white": 391,
      "block_discrepancy": -54
    },
    {
      "block": 2,
      "start_t": 1456,
      "end_t_inclusive": 2183,
      "black": 371,
      "white": 357,
      "block_discrepancy": 14
    },
    {
      "block": 3,
      "start_t": 2184,
      "end_t_inclusive": 2911,
      "black": 368,
      "white": 360,
      "block_discrepancy": 8
    },
    {
      "block": 4,
      "start_t": 2912,
      "end_t_inclusive": 3639,
      "black": 372,
      "white": 356,
      "block_discrepancy": 16
    },
    {
      "block": 5,
      "start_t": 3640,
      "end_t_inclusive": 4367,
      "black": 371,
      "white": 357,
      "block_discrepancy": 14
    },
    {
      "block": 6,
      "start_t": 4368,
      "end_t_inclusive": 5095,
      "black": 346,
      "white": 382,
      "block_discrepancy": -36
    },
    {
      "block": 7,
      "start_t": 5096,
      "end_t_inclusive": 5823,
      "black": 378,
      "white": 350,
      "block_discrepancy": 28
    }
  ],
  "block_discrepancy_min": -62,
  "block_discrepancy_max": 74,
  "blocks_with_control_excess_50": 1,
  "total_black": 23399,
  "total_white": 23193,
  "lag_comparisons": [
    {
      "lag": 727,
      "comparisons": 46592,
      "matching_pairs": 23141,
      "match_fraction": 0.49667324862637363
    },
    {
      "lag": 728,
      "comparisons": 46592,
      "matching_pairs": 23232,
      "match_fraction": 0.49862637362637363
    },
    {
      "lag": 729,
      "comparisons": 46592,
      "matching_pairs": 23186,
      "match_fraction": 0.49763907967032966
    },
    {
      "lag": 736,
      "comparisons": 46592,
      "matching_pairs": 23163,
      "match_fraction": 0.4971454326923077
    }
  ]
}