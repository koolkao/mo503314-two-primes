import sys, itertools, math, time, json, os
sys.argv = sys.argv[:1] + sys.argv[1:]
from sympy import primerange
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import fast
LIM = int(sys.argv[1]); TBUDGET = float(sys.argv[2]); state = 'state.json'
P = [p for p in primerange(5, 400)]
subsets = []
for k in (2, 3, 4):
    for c in itertools.combinations(P, k):
        mm = math.prod(c)
        if mm <= LIM: subsets.append(c)
subsets.sort(key=math.prod)
done = set(map(tuple, json.load(open(state)))) if os.path.exists(state) else set()
t0 = time.time(); n = 0
for c in subsets:
    if c in done: continue
    if math.prod(c) <= 4200: done.add(c); continue   # covered by exhaustive search.py
    fast.run(list(c), 10**9)
    done.add(c); n += 1
    if time.time() - t0 > TBUDGET: break
json.dump(sorted(done), open(state, 'w'))
print("subsets done this burst", n, "total done", len(done), "of", len(subsets), "last", c, file=sys.stderr)
