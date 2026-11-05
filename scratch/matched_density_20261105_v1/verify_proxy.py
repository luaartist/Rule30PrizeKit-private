import importlib.util, random, sys, time
from pathlib import Path
sys.path.insert(0, '.')
from forest_proxy import build_proxy

MODEL = Path('C:/Users/walla/source/repos/springboard/models/grok_400_trees.py')
spec = importlib.util.spec_from_file_location('g', str(MODEL))
mod = importlib.util.module_from_spec(spec); spec.loader.exec_module(mod)
NAMES = ([f'randomforest_tree{i}' for i in range(200)] +
         [f'extratrees_tree{i}' for i in range(200)])
REAL = [getattr(mod, n) for n in NAMES]

t0 = time.time()
px = build_proxy(MODEL, NAMES)
print(f'proxy built in {time.time()-t0:.1f}s; {len(px)} trees')

rng = random.Random(0)
bad = 0
for trial in range(20):
    feat = [rng.choice([-0.5, 0.5]) for _ in range(100)]
    for j, n in enumerate(NAMES):
        a = REAL[j](feat)
        b = px[n]['value'](feat)
        if a != b:
            bad += 1
            if bad <= 3:
                print(f'  MISMATCH {n} trial{trial}: real {a} proxy {b}')
    # interior point too
    feat2 = [rng.uniform(-3, 3) for _ in range(100)]
    for j, n in enumerate(NAMES):
        if REAL[j](feat2) != px[n]['value'](feat2):
            bad += 1
print(f'comparisons: {20*2*400}, mismatches: {bad}')

# leaf id stability + distinct-value check
feat = [-0.5]*100
ids = [px[n]["leaf"](feat)[1] for n in NAMES]
vls = [px[n]["leaf"](feat)[0] for n in NAMES]
print(f'leaf ids distinct per tree? sample: {ids[:5]}')
print(f'id/None check: {sum(1 for i in ids if i is None)} None')
