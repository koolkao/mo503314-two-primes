# Written by the Fable referee of NOTE.md Part I (v0.2.0); copied unchanged apart from this line.
import numpy as np, itertools, math, sys
from math import gcd
rng=np.random.default_rng(1)
def crt_units(primes):
    M=math.prod(primes); return M
# ---------- Lemma 3 test: linear map (A,B)->prod(I-P_j)h injective on K-invariant fns
def subgroup(q,order):
    # subgroup of U_q of given order
    for g in range(2,q):
        if all(pow(g,(q-1)//f,q)!=1 for f in range(2,q) if (q-1)%f==0 and all(f%t for t in range(2,f))):
            break
    h=pow(g,(q-1)//order,q); return sorted({pow(h,i,q) for i in range(order)})
def lemma3(qs,orders):
    M=math.prod(qs); r=len(qs)
    coords=lambda x: tuple(x%q for q in qs)
    units=[x for x in range(M) if gcd(x,M)==1]
    # K orbits on U_M
    Ks=[subgroup(q,o) for q,o in zip(qs,orders)]
    from sympy.ntheory.modular import crt
    Kel=[int(crt(qs,list(t))[0]) for t in itertools.product(*Ks)]
    orb={}; reps=[]
    for x in units:
        if x in orb: continue
        reps.append(x)
        for t in Kel: orb[x*t%M]=len(reps)-1
    n=len(reps)
    uidx={x:i for i,x in enumerate(units)}
    # matrix: variables A-orbits (n), B-orbits (n); rows: x in U_M value of h
    Hm=np.zeros((len(units),2*n))
    for x in units:
        a=(x+1)%M; b=(x-1)%M
        if a in orb: Hm[uidx[x],orb[a]]+=1
        if b in orb: Hm[uidx[x],n+orb[b]]+=1
    # apply prod (I-P_j)
    T=Hm.reshape([q-1 for q in qs]+[2*n]) if False else None
    # units ordering isn't product ordering; build tensor explicitly
    shape=[q-1 for q in qs]
    Tn=np.zeros(shape+[2*n])
    for x in units:
        Tn[tuple(c-1 for c in coords(x))]=Hm[uidx[x]]
    for j in range(r):
        Tn=Tn-Tn.mean(axis=j,keepdims=True)
    R=Tn.reshape(-1,2*n)
    rank=np.linalg.matrix_rank(R,tol=1e-8)
    return rank,2*n
for qs,orders in [([7],[3]),([13],[3]),([7],[2]),([7],[1]),([7,13],[3,3]),([7,13],[3,2]),([7,13],[3,1]),([7,11],[3,5]),([7,13,19],[3,3,3]),([7,13,19],[3,3,9]),([11,13],[5,3]),([7,13],[6,3])]:
    rk,n=lemma3(qs,orders)
    print("Lemma3",qs,orders,"rank",rk,"of",n,"INJECTIVE" if rk==n else "kernel dim %d"%(n-rk))
