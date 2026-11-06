#!/usr/bin/env python3
"""Wrapper: run forest_as_tool's logic with the traceback written to a file (PowerShell eats stderr)."""
import runpy, sys, traceback, pathlib

here = pathlib.Path(__file__).resolve().parent
log = here / "fa_trace.txt"
try:
    runpy.run_path(str(here / "forest_as_tool.py"), run_name="__main__")
except BaseException:
    log.write_text(traceback.format_exc(), encoding="utf-8")
    sys.exit(1)
log.write_text("OK\n", encoding="utf-8")