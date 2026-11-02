"""Compute the first N bits of the Rule 30 center column locally (bit-parallel big ints).
Writes packed bytes (MSB = earliest step, same layout as the Wolfram resource) + sha256 + count of ones.
Usage: python rule30_center_local.py N out.bin
"""
import sys, hashlib, time

N = int(sys.argv[1]); out = sys.argv[2]
W = 2 * N + 3                      # light cone: no boundary effect within N steps
mask = (1 << W) - 1
c = N + 1
x = 1 << c                         # bit i = cell i
probe = 1 << c
bits = bytearray((N + 7) // 8)
ones = 0
t = time.time()
for s in range(N):
    if x & probe:
        bits[s >> 3] |= 0x80 >> (s & 7)
        ones += 1
    # new[i] = x[i-1] XOR (x[i] OR x[i+1])
    x = (((x << 1) ^ (x | (x >> 1))) & mask)
    if s and s % 100000 == 0:
        print(s, round(time.time() - t, 1), "s", flush=True)
open(out, "wb").write(bits)
print("bits", N, "ones", ones, "zeros", N - ones)
print("sha256", hashlib.sha256(bytes(bits)).hexdigest())
print("first64", "".join(str((bits[i >> 3] >> (7 - (i & 7))) & 1) for i in range(64)))
