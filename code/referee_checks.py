# Written by the Fable referee of NOTE.md Part I (v0.2.0); copied unchanged apart from this line.
import numpy as np, itertools, math, sys, cmath
from math import gcd
from sympy.ntheory.modular import crt
from sympy import totient, factorint

def odd_elems(primes):
    """all r in U_m of odd order with r !=1 mod each p"""
    m=math.prod(primes)
    per=[]
    for p in primes:
        o=p-1
        while o%2==0: o//=2
        per.append([x for x in range(2,p) if pow(x,o,p)==1])
    return m,[int(crt(primes,list(t))[0]) for t in itertools.product(*per)]
def order(r,m):
    k=1;x=r
    while x!=1: x=x*r%m;k+=1
    return k
def groups(primes):
    m,els=odd_elems(primes)
    seen={}
    for r in els:
        d=order(r,m)
        if gcd(d,m)!=1: continue
        H=frozenset(pow(r,i,m) for i in range(d))
        seen[H]=d
    return m,seen
def logPhi(m,G):
    k=np.arange(1,m)
    out=np.zeros(m-1)
    with np.errstate(divide='ignore'):
        for g in G:
            if g==1: continue
            out+=np.log(np.abs(1-np.exp(2j*np.pi*((k*(g-1))%m)/m)))
    return out
def test_theorem(primes):
    m,gs=groups(primes)
    byd={}
    for H,d in gs.items(): byd.setdefault(d,[]).append(H)
    bad=0;tot=0
    for d,L in byd.items():
        sigs=[]
        for H in L:
            G=set(H)|{(-h)%m for h in H}
            s=logPhi(m,G); s=np.where(np.isfinite(s),s,-99.0)
            sigs.append(s)
        tot+=len(L)
        for i in range(len(L)):
            for j in range(i+1,len(L)):
                if np.max(np.abs(sigs[i]-sigs[j]))<1e-7: bad+=1; print("COUNTEREXAMPLE",m,d,sorted(L[i])[:4],sorted(L[j])[:4])
    print("theorem brute force m=%d primes=%s: %d subgroups, %d degrees, collisions=%d"%(m,primes,tot,len(byd),bad),flush=True)
    return m,gs

def test_2b(primes,H):
    m=math.prod(primes)
    G=set(H)|{(-h)%m for h in H}
    lp=logPhi(m,G)
    units=[u for u in range(1,m) if gcd(u,m)==1]
    logN=sum(lp[u-1] for u in units)
    pred=0
    for q in primes:
        K=[g for g in G if g%(m//q)==1]
        assert all(g in H for g in K)
        pred+=int(totient(m//q))*(len(K)-1)*math.log(q)
    return abs(logN-pred)

def test_ddag(primes,H1,H2,j):
    """check (‡) for index j, requires G_i injective mod m/p_j and equal images"""
    m=math.prod(primes); p=primes[j]; mp=m//p
    Gs=[set(H)|{(-h)%m for h in H} for H in (H1,H2)]
    f=lambda x: (x%m in Gs[0])-(x%m in Gs[1])
    Ls=[{g%mp for g in G if g%p==1} for G in Gs]
    mLs=[{(-x)%mp for x in L} for L in Ls]
    err=0
    for xp in range(mp):
        if gcd(xp,mp)!=1: continue
        lhs=0
        for xj in range(1,p):
            x=int(crt([mp,p],[xp,xj])[0])
            lhs+=f(x+1)+f(x-1)
        a=(xp+1)%mp;b=(xp-1)%mp
        rhs=((a in Ls[1])-(a in Ls[0]))+((b in mLs[1])-(b in mLs[0]))
        err+= lhs!=rhs
    return err

def test_2c_identity(primes,H):
    """sum_u psibar(u) log Phi_G(xi^u) == T(psi) * sum_{g,g-1 unit} psi(g-1) for an even primitive psi"""
    m=math.prod(primes)
    G=set(H)|{(-h)%m for h in H}
    lp=logPhi(m,G)
    # build character: product of chars on each prime via primitive roots, exponents e_j nonzero, total even
    def prim_root(p):
        for g in range(2,p):
            if order(g,p)==p-1: return g
    dl=[]
    for p in primes:
        g=prim_root(p); t={}; x=1
        for i in range(p-1): t[x]=i; x=x*g%p
        dl.append(t)
    worst=0
    for es in [(1,1,2)[:len(primes)],(2,4,2)[:len(primes)],(1,3,2)[:len(primes)],(3,5,4)[:len(primes)]]:
        par=sum(e*((p-1)//2)*2/(p-1) for e,p in zip(es,primes))  # psi(-1)=exp(pi i sum e)
        if sum(es)%2: continue
        if any(e%(p-1)==0 for e,p in zip(es,primes)): continue
        psi=lambda x: cmath.exp(2j*math.pi*sum(e*dl[i][x%p]/(p-1) for i,(e,p) in enumerate(zip(es,primes)))) if gcd(x,m)==1 else 0
        units=[u for u in range(1,m) if gcd(u,m)==1]
        lhs=sum(np.conj(psi(u))*lp[u-1] for u in units)
        T=sum(np.conj(psi(w))*math.log(abs(1-cmath.exp(2j*math.pi*w/m))) for w in units)
        rhs=T*sum(psi((g-1)%m) for g in G if g!=1)
        worst=max(worst,abs(lhs-rhs)); assert abs(T)>1e-6
    return worst

if __name__=="__main__":
    which=sys.argv[1]
    if which=="thm":
        for primes in [[7,13],[7,19],[13,19],[7,31],[7,13,19],[7,13,31],[7,19,37],[13,19,37],[7,13,19,37]]:
            test_theorem(primes)
    else:
        import random
        random.seed(3)
        for primes in [[7,13,19],[7,13,31],[7,19,37]]:
            m,gs=groups(primes)
            Hs=list(gs.items())
            random.shuffle(Hs)
            w2b=0;w2c=0
            for H,d in Hs[:12]:
                w2b=max(w2b,test_2b(primes,H))
            for H,d in Hs[:4]:
                w2c=max(w2c,test_2c_identity(primes,H))
            print(primes,"2(b) norm formula max err",w2b,"; 2(c) character identity max err",w2c,flush=True)
            # (‡): pairs with same d, both injective mod m/p_j with equal images
            n=0;errs=0;difL=0
            for (H1,d1),(H2,d2) in itertools.combinations(Hs,2):
                if d1!=d2: continue
                for j,p in enumerate(primes):
                    mp=m//p
                    I1={h%mp for h in H1}; I2={h%mp for h in H2}
                    if len(I1)==d1 and I1==I2 and H1!=H2:
                        errs+=test_ddag(primes,H1,H2,j); n+=1
                        if n>=25: break
                if n>=25: break
            print(primes,"(‡) tested on",n,"(pair,j) instances with G1!=G2, mismatches:",errs,flush=True)
