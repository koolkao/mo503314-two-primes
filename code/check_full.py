# Numerical checks for NOTE.md Part I (v0.2.0), written by Lane A.
# Numeric checks of Lemma 2(b) (norm formula), 2(c) (primitive even character identity) and (‡) on squarefree m.
import math, cmath, itertools, random
from sympy import primitive_root, factorint, totient
def subgroups(m, d):
    out = {}
    for r in range(2, m):
        if math.gcd(r, m) != 1 or math.gcd(r-1, m) != 1: continue
        x, k = r, 1
        while x != 1: x = x*r % m; k += 1
        if k != d: continue
        S = frozenset(pow(r, c, m) for c in range(d))
        out.setdefault(S, r)
    return out
def Phi_log(G, m, u):
    return sum(math.log(abs(1 - cmath.exp(2j*math.pi*u*(g-1)/m))) for g in G if g != 1)
def chars(m):
    ps = list(factorint(m)); gens = [primitive_root(p) for p in ps]
    # characters as tuples of exponents a_j mod p_j-1
    for a in itertools.product(*[range(p-1) for p in ps]):
        yield ps, gens, a
def chi(x, ps, gens, a):
    v = 0.0
    for p, g, aj in zip(ps, gens, a):
        xp = x % p
        if xp == 0: return 0
        # discrete log
        e = 0; y = 1
        while y != xp: y = y*g % p; e += 1
        v += aj*e/(p-1)
    return cmath.exp(2j*math.pi*v)
random.seed(0)
for m, d in [(7*13*19, 9), (7*11*31, 15), (7*13*19, 3), (11*31*61, 15)]:
    sg = subgroups(m, d)
    print("m", m, "d", d, "subgroups", len(sg))
    for S, r in list(sg.items())[:2]:
        G = set(S) | {(-x) % m for x in S}
        U = [u for u in range(1, m) if math.gcd(u, m) == 1]
        # 2(b) norm
        lhs = sum(Phi_log(G, m, u) for u in U)
        ps = list(factorint(m)); rhs = 0
        for q in ps:
            K = [g for g in G if (g-1) % (m//q) == 0]
            rhs += int(totient(m//q))*(len(K)-1)*math.log(q)
        print("  r", r, "norm lhs %.6f rhs %.6f" % (lhs, rhs))
        # 2(c) on a few primitive even characters
        cnt = 0
        for ps_, gens, a in chars(m):
            if any(aj == 0 for aj in a): continue
            if abs(chi(m-1, ps_, gens, a) - 1) > 1e-9: continue
            cnt += 1
            if cnt > 3: break
            L = sum(chi(u, ps_, gens, a).conjugate()*Phi_log(G, m, u) for u in U)
            T = sum(chi(w, ps_, gens, a).conjugate()*math.log(abs(1-cmath.exp(2j*math.pi*w/m))) for w in U)
            Ssum = sum(chi(g-1, ps_, gens, a) for g in G if g != 1 and math.gcd(g-1, m) == 1)
            print("   2(c): |L - T*S| = %.2e  |T| = %.3f" % (abs(L - T*Ssum), abs(T)))
