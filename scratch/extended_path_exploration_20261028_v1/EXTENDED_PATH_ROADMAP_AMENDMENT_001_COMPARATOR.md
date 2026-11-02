# Amendment 001 to EXTENDED_PATH_ROADMAP.md — real comparator on Modal (Lane B upgrade)

Date: 2026-10-28. Author: AGENT006 at user direction ("if modal is hosting
debian volumes, the comparator can play out there from the app cleanly").

## Change

Lane B (R30-LN-210 / R30-VM-050) is upgraded from comparator-STYLE to a REAL
comparator attempt:

- The verify image is Debian + elan; comparator + lean4export + landrun are
  just more native tools. Build them once into a Modal image layer
  (lean4export pinned to our toolchain leanprover/lean4:v4.35.0 so it can
  load our oleans), keep challenge/solution modules on the volume inside a
  minimal Lake wrapper project, and run `lake env comparator <config.json>`
  in-app, exactly mirroring openai-math's documented workflow
  (ComparatorChallenges/README.md: install the three tools on PATH, then
  `lake env comparator ComparatorChallenges/<X>.json`).
- If it passes, R30-VM-050 gets real comparator evidence for
  delta5/7/8_branch_a_complete_exclusion; the comparator-style pack from the
  291-job cascade remains as prior partial evidence and is NOT retroactively
  relabeled. If it fails (e.g. landrun sandbox unavailable in-container),
  the failure is recorded verbatim and Lane B stays comparator-style.

## Honesty rules (unchanged)

- comparator_run stays false in all delivered artifacts unless the real
  binary produced exit 0; results land in
  scratch/comparator_lane_b_20261028_v1/ with their own addendum.
- Nothing here promotes Delta=8 or claims Problem1 (R30-GATE-500/520).

## Work area

scratch/comparator_lane_b_20261028_v1/ (scripts, wrapper project, logs).
Modal app: rule30-lean-verify sibling image with the comparator toolchain
baked in (app rule30-lean-comparator).
