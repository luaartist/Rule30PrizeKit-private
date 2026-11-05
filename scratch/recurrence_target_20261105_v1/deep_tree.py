import time, sys
src = open('avoidance_tree.py').read().split('print("== parity')[0]
exec(src)

t0 = time.time()
for W in (0, 3):
    frontier = [()]
    print('W =', W, flush=True)
    for n in range(1, 21):
        nxt = []
        for p in frontier:
            for bit in (0, 1):
                q = p + (bit,)
                if survives(list(q), W):
                    nxt.append(q)
        frontier = nxt
        if not frontier:
            print('   DIED at n =', n, ' time =', round(time.time() - t0, 1), flush=True)
            break
        if n in (10, 13, 16, 18, 20):
            print('   n =', n, ' survivors =', len(frontier),
                  ' time =', round(time.time() - t0, 1), flush=True)
    else:
        print('   survived cap n = 20, survivors =', len(frontier),
              ' time =', round(time.time() - t0, 1), flush=True)