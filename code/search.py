# MO 503314: find (m,d,r1,r2) with d odd, gcd(m,d)=1, ord_m(r_i)=d, gcd(r_i-1,m)=1,
# prod_{u=1}^{d-1}(1-x^{r^u-1})(1-x^{-r^u-1}) equal mod x^m-1, but <r1> != <r2>.
import sys, math, numpy as np
from collections import defaultdict
P1=2147483629
def mulfac(v, a, m):  # v * (1 - x^a) mod x^m-1, coefficients mod P1 (hash); hits re-verified exactly
    return (v - np.roll(v, a % m)) % P1
def inv(m, r, d):
    v = np.zeros(m, dtype=object); v[0] = 1
    v = np.zeros(m, dtype=np.int64); v[0] = 1
    p = r % m
    for u in range(1, d):
        v = mulfac(v, p - 1, m); v = mulfac(v, -p - 1, m)
        p = p * r % m
    return v
def exact(m, r, d):
    v = [0]*m; v[0] = 1; p = r % m
    for u in range(1, d):
        for a in (p - 1, -p - 1):
            a %= m; v = [v[i] - v[(i - a) % m] for i in range(m)]
        p = p * r % m
    return v
def order(r, m):
    x, k = r % m, 1
    while x != 1:
        x = x * r % m; k += 1
        if k > m: return None
    return k
CNT=[0]
lo, hi = int(sys.argv[1]), int(sys.argv[2]); dmode = sys.argv[3] if len(sys.argv) > 3 else 'odd'
for m in range(lo, hi + 1):
    units = [r for r in range(2, m) if math.gcd(r, m) == 1 and math.gcd(r - 1, m) == 1]
    byd = defaultdict(dict)  # d -> subgroup(frozenset) -> rep
    for r in units:
        d = order(r, m)
        if d is None or d < 2: continue
        if dmode == 'odd' and d % 2 == 0: continue
        if math.gcd(m, d) != 1: continue
        sg = frozenset(pow(r, c, m) for c in range(d))
        if sg not in byd[d]: byd[d][sg] = r
    global_n = sum(len(s) for s in byd.values()); CNT[0] += global_n
    for d, sgs in byd.items():
        if len(sgs) < 2: continue
        h = defaultdict(list)
        for sg, r in sgs.items():
            v = inv(m, r, d)
            h[v.tobytes()].append(r)
        for k, rs in h.items():
            if len(rs) > 1:
                ex = {}
                for r in rs: ex.setdefault(tuple(exact(m, r, d)), []).append(r)
                for kk, g in ex.items():
                    if len(g) > 1: print("HIT", m, d, g, flush=True)
    if m % 200 == 0: print("done", m, file=sys.stderr, flush=True)
print("subgroups examined", CNT[0], file=sys.stderr)
