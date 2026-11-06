#!/usr/bin/env python3
import runpy, sys, traceback, pathlib
here = pathlib.Path(__file__).resolve().parent
log = here / "a4_trace.txt"
try:
    runpy.run_path(str(here / "a4_coeffs.py"), run_name="__main__")
    log.write_text("OK\n", encoding="utf-8")
except BaseException:
    log.write_text(traceback.format_exc(), encoding="utf-8"); sys.exit(1)
