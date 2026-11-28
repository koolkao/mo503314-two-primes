# Fast hash search for MO 503314 odd-d counterexamples over squarefree m built from given primes.
# Invariant: Psi(k) = prod_{u=1}^{d-1} (1 - w^{k(r^u-1)})(1 - w^{k(-r^u-1)}) mod P, w of order m mod P,
# evaluated at one k per divisor level e|m (k = (m/e)*unit) plus extra random k; collisions re-verified exactly.
import sys, math, itertools, random
from collections import defaultdict
from sympy import isprime, primitive_root, divisors
random.seed(1)
def bigprime(m):
    t = (2**61)//m
    while True:
        P = t*m + 1
        if isprime(P): return P
        t -= 1
def elem_of_order(m, P):
    g = primitive_root(P)
    return pow(g, (P-1)//m, P)
def crt(res, mods):
    x, M = 0, 1
    for a, n in zip(res, mods):
        # solve x ≡ a mod n
        t = ((a - x) * pow(M, -1, n)) % n
        x += M*t; M *= n
    return x % M
def exact(m, r, d):
    import numpy as np
    P1 = 2147483629
    v = np.zeros(m, dtype=np.int64); v[0] = 1; p = r % m
    for u in range(1, d):
        for a in (p - 1, -p - 1):
            v = (v - np.roll(v, a % m)) % P1
        p = p*r % m
    v2 = np.zeros(m, dtype=np.int64); v2[0] = 1; p = r % m   # second modulus
    P2 = 2147483587
    for u in range(1, d):
        for a in (p - 1, -p - 1):
            v2 = (v2 - np.roll(v2, a % m)) % P2
        p = p*r % m
    return v.tobytes() + v2.tobytes()
def run(primes, dmax, allmode=False):
    m = math.prod(primes)
    P = bigprime(m); w = elem_of_order(m, P)
    ks = []
    for e in divisors(m):
        if e == 1: continue
        for _ in range(2):
            while True:
                u = random.randrange(1, e)
                if math.gcd(u, e) == 1: break
            ks.append((m//e)*u)
    L = 1
    for p in primes: L = L*(p-1)//math.gcd(L, p-1)
    gens = {p: primitive_root(p) for p in primes}
    hits = 0
    for d in divisors(L):
        if allmode:
            if d < 2 or d > dmax or math.gcd(d, m) != 1: continue
        elif d % 2 == 0 or d < 9 or d > dmax or isprime(d) or math.gcd(d, m) != 1: continue
        # choices per prime: elements of order d_p | gcd(d,p-1), d_p>1, as residues mod p
        choices = []
        for p in primes:
            opts = []
            for dp in divisors(math.gcd(d, p-1)):
                if dp == 1: continue
                base = pow(gens[p], (p-1)//dp, p)
                for j in range(1, dp):
                    if math.gcd(j, dp) == 1: opts.append((dp, pow(base, j, p)))
            choices.append(opts)
        seen = set(); table = defaultdict(list)
        for combo in itertools.product(*choices):
            if math.lcm(*[c[0] for c in combo]) != d: continue
            r = crt([c[1] for c in combo], primes)
            key = min(pow(r, c, m) for c in range(1, d) if math.gcd(c, d) == 1)
            if key in seen: continue
            seen.add(key)
            # orbit
            orb = [pow(r, u, m) for u in range(1, d)]
            sig = []
            for k in ks:
                val = 1
                for h in orb:
                    val = val * (1 - pow(w, (k*(h-1)) % m, P)) % P
                    val = val * (1 - pow(w, (k*(-h-1)) % m, P)) % P
                sig.append(val)
            table[tuple(sig)].append(r)
        for sig, rs in table.items():
            if len(rs) > 1:
                if m <= 200000:
                    ex = defaultdict(list)
                    for r in rs: ex[exact(m, r, d)].append(r)
                    for g in ex.values():
                        if len(g) > 1: print("HIT", primes, m, d, g, flush=True); hits += 1
                else:
                    print("CAND", primes, m, d, rs, flush=True); hits += 1
        print("done", primes, m, "d", d, "subgroups", len(seen), file=sys.stderr, flush=True)
    return hits
if __name__ == "__main__":
    primes = [int(x) for x in sys.argv[1].split(',')]; dmax = int(sys.argv[2])
    run(primes, dmax, len(sys.argv) > 3 and sys.argv[3] == 'all')
