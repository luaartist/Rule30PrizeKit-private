import traceback, sys
try:
    exec(compile(open("deep_crystal.py", encoding="utf-8").read(), "deep_crystal.py", "exec"))
except BaseException:
    with open("deep_err.txt", "w", encoding="utf-8") as f:
        f.write(traceback.format_exc())
    print("ERROR written to deep_err.txt")
