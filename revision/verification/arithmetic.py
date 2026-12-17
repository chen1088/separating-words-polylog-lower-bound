#!/usr/bin/env python3
"""Check the residue construction in Section 10, including repeated prime powers.
All arithmetic is integral. No packages beyond Python 3.10 or later are needed.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import combinations
from math import gcd, prod, isqrt
from random import Random
from functools import lru_cache
import json

@lru_cache(None)
def factors(h):
    assert h > 0
    ans, p = {}, 2
    while p*p <= h:
        while h % p == 0:
            h //= p
            ans[p] = ans.get(p, 0) + 1
        p += 1 if p == 2 else 2
    if h > 1:
        ans[h] = 1
    return ans

@lru_cache(None)
def prime(i):
    if i < len(PRIMES):
        return PRIMES[i]
    j = PRIMES[-1] + 2
    while len(PRIMES) <= i:
        if all(j%p for p in PRIMES if p*p <= j):
            PRIMES.append(j)
        j += 2
    return PRIMES[i]

PRIMES=[2,3,5,7,11,13]

def nonzero_square(z,p):
    return pow(z,(p-1)//2,p) == 1

def node(H,R,Z0=1):
    H = tuple(sorted(set(H)))
    n = len(H)
    assert n and R >= max(H) and not R & (R-1) and all(t%2 for t in H)
    # Count powers independently instead of estimating valuations.
    counts = Counter((p,a) for h in H for p,e in factors(h).items() for a in range(1,e+1))
    e = {p:max([0]+[a for (u,a),x in counts.items() if u==p and 8*x>=n])
         for p in set(p for p,a in counts)}
    D=prod(p**a for p,a in e.items())
    assert D<=R**8
    residual={h:h//gcd(h,D) for h in H}
    H0=tuple(h for h in H if residual[h]==1)
    masks={p:frozenset(h for h in H if residual[h]%p==0) for p in e}
    assert all(8*len(v)<n for v in masks.values())
    if len(H0)==n:
        return None
    special=2*len(H0)>=n
    if special:
        T=set(H)-set(H0)
        exc=[p for p in e if masks[p]]
        Z=0
    else:
        # Existence argument gives a successful Z in [1,R]. The set may
        # cover more periods than the subcollection designated in the proof.
        for z in range(Z0,Z0+R):
            Z=(z-1)%R+1
            exc=[]
            T=set()
            for p in sorted(e):
                if masks[p] and not nonzero_square(Z,p):
                    T.update(masks[p])
                    exc.append(p)
                    if 8*len(T)>=n:break
            if 8*len(T)>=n:break
        assert 8*len(T)>=n and 4*len(T)<=n
    S=tuple(h for h in H if h not in T)
    T=tuple(sorted(T))
    assert set(S) and set(T) and 8*len(T)<=7*n
    assert (special and set(S)==set(H0)) or 8*len(S)<=7*n
    assert [h for h in H if any(h%(p**(e[p]+1))==0 for p in exc)]==list(T)
    g=tuple(residual[h] for h in S)
    assert all(gcd(y,p)==1 for y in g for p in exc)
    return Node(H,R,D,e,tuple(exc),S,T,Z,g)

@dataclass
class Node:
    H: tuple
    R: int
    D: int
    e: dict
    exc: tuple
    S: tuple
    T: tuple
    Z: int
    g: tuple

    def offset(self,i,aux=None):
        if aux is not None:
            return aux**self.e[aux]*(1+aux*i)
        if self.Z==0:
            return self.D*prime(self.R+i)
        u=i%self.R
        y=self.g[u] if u<len(self.g) else 1
        return self.D*(self.Z*(self.R**2+1+i)**2-y*y)

    def root(self,h,aux=None):
        if aux:
            u=h//(aux**factors(h).get(aux,0))
            return (-pow(aux,-1,u))%u if u>1 else 0
        if self.Z==0:return 0
        j=self.S.index(h)
        t=(-(self.R**2+1+j)*pow(self.R,-1,h))%h if h>1 else 0
        return self.R*t+j

    def selected(self,h):
        return next(p for p in self.exc if h%(p**(self.e[p]+1))==0)

def check_split(s,stat,rng,long=False):
    if s is None:return
    stat['splits']+=1
    stat['quadratic_splits' if s.Z else 'frequent_splits']+=1
    if any(s.e[p] for p in s.exc):stat['splits_with_residual_prime_power']+=1
    if any(s.Z and s.Z%p==0 for p in s.exc):stat['zero_mod_excluded_prime']+=1
    # The frequent-prime case uses p_{R+i}. Avoid extremely large indices
    # when validating its elementary divisibility fact.
    probe=[0,1,2,4,8,9,14,16]
    if s.Z:
        probe.extend([s.R-1,s.R,s.R+1,s.R**2-1,2**139+7])
        probe.extend(rng.randrange(s.R**2) for j in range(8 if long else 1))
    for aux in (None,)+s.exc:
        for i in probe:
            a=s.offset(i,aux)
            assert a>0 and a<s.offset(i+1,aux)
            assert a<=2**(32*(s.R.bit_length()+max(0,(i-1).bit_length())))
            stat['monotonicity_and_size']+=1
        for h in s.S:
            idx=s.root(h,aux)
            assert 0<=idx<s.R*h and s.offset(idx,aux)%h==0
            stat['explicit_roots']+=1
            if not s.Z and aux is None and s.R*h>7000:
                # All offsets are divisible by D in this case.
                assert s.D%h==0
                continue
            for i in (0,idx,2,9):
                assert (s.offset(i+s.R*h,aux)-s.offset(i,aux))%h==0
                stat['periodicity']+=1
            if long and s.R*h<=4096:
                assert any(s.offset(j,aux)%h==0 for j in range(s.R*h))
    for h in s.T:
        p=s.selected(h)
        w=p**(s.e[p]+1)
        assert h%w==0 and w<=s.R
        if s.Z:assert not nonzero_square(s.Z,p)
        for i in probe:
            assert s.offset(i)%h and s.offset(i)%w
            assert s.offset(i,p)%w==w//p
            stat['missing_roots_and_constant_shift']+=1
        if s.Z and long and s.R*h<=4096:
            assert all(s.offset(i)%h for i in range(s.R*h))
            stat['whole_period_avoidance']+=1

def follow(H,R,rng,stat,depth=0):
    assert depth<=8*R.bit_length()
    s=node(H,R,rng.randrange(1,R+1))
    if s is None:
        from math import lcm
        assert lcm(*H)<=R**8
        stat['leaf_checks']+=1
        return depth
    check_split(s,stat,rng)
    return max(follow(child,R,rng,stat,depth+1) for child in (s.S,s.T))

def main():
    stat=Counter()
    rng=Random(261221244)
    # Deliberately lower the cutoff for small dense examples. All proofs
    # of the residue construction now use only oddness of the periods.
    for R in (8,16,32,64,128,256):
        H=tuple(range(1,R,2))
        dep=follow(H,R,rng,stat)
        stat['maximum_tree_depth']=max(dep,stat['maximum_tree_depth'])
    H=(1,3,5,7,9,11,13,15,17,19,21,23,25,27,29,31)
    for n in (9,10):
        for group in combinations(H[:13],n):
            check_split(node(group,32,rng.randrange(1,33)),stat,rng)
            stat['exhaustive_subsets']+=1
    for R in (32,64,128):
        for j in range(40):
            H=tuple(sorted(rng.sample(range(1,R,2),rng.randrange(9,R//2+1))))
            check_split(node(H,R,rng.randrange(1,R+1)),stat,rng,j<5)
            stat['random_subsets']+=1
    for R in (64,128):
        check_split(node(tuple(range(1,R,2)),R,3),stat,rng,True)
    # Force p|D and v_p(h)>v_p(D). All S periods have exponent at most one.
    H=(1,3,5,7,9,11,13,15,17,19,21,23,25,29,31,33,35)
    s=node(H,64,3)
    assert 3 in s.exc and s.e[3]==1 and 9 in s.T
    check_split(s,stat,rng,True)
    # Genuine large cutoff at the least ambient log size of the paper.
    R=2**128
    B=128*(65+4**2)
    candidates=[j for j in range(B+1,B+500) if factors(j)=={j:1}]
    H=tuple(candidates[:24]+[candidates[0]**2]+[candidates[0]*q for q in candidates[1:9]])
    s=node(H,R,candidates[0])
    assert s.Z and all(p>B for h in H for p in factors(h))
    check_split(s,stat,rng)
    stat['full_cutoff_splits']+=1
    for key in ('splits_with_residual_prime_power','frequent_splits','quadratic_splits','zero_mod_excluded_prime','whole_period_avoidance'):
        assert stat[key]>0
    print(json.dumps(dict(sorted(stat.items())),indent=2))

if __name__=='__main__': main()
