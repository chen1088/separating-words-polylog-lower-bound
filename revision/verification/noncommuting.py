#!/usr/bin/env python3
"""Exact finite tests of the positive-word constructions. Uses the right action convention.
The deliberately small A5 model permits exhaustive checks of each element. It
tests the algebra of substitution without estimating the asymptotic constants.
"""
from itertools import permutations,product
from random import Random
from collections import Counter
from math import gcd
import json

G=[g for g in permutations(range(5)) if sum(g[i]>g[j] for i in range(5) for j in range(i+1,5))%2==0]
I=range(60)
assert len(G)==60
idx={z:i for i,z in enumerate(G)}
mul=[[idx[tuple(y[a] for a in x)] for y in G] for x in G]
inv=[r.index(0) for r in mul]
def prod(xs):
    z=0
    for x in xs:z=mul[z][x]
    return z
def conj(x,y):
    # x y x^{-1}
    return mul[mul[x][y]][inv[x]]
def comm(x,y):
    return mul[conj(x,y)][inv[y]]
pw=[[prod([g]*a) for a in range(60)] for g in I]
def power(g,n):return pw[g][n%60]
def order(g):return next(j for j in range(1,61) if power(g,j)==0)
cycles=[x for x in I if order(x)==3]
assert len(cycles)==20
rng=Random(10882612)
def r():return rng.randrange(60)
stat=Counter()

def check_pair_formula():
    # Search for a class product and build actual conjugators as words of length two.
    classes={z:{conj(t,z):t for t in I} for z in I}
    reps=[z for z in I if min(classes[z])==z and z]
    for z1,z2 in product(reps,repeat=2):
        hit={mul[x][y]:(classes[z1][x],classes[z2][y]) for x in classes[z1] for y in classes[z2]}
        if len(hit.keys()&set(range(1,60)))==59:break
    else:raise AssertionError('no classes')
    Z=(z1,z2)
    def pairval(Y,word):
        if word is None:return 0
        j,k=word
        return mul[conj(j,Y[0])][conj(k,Y[1])]
    def gate(data,X,Y):
        ans=[]
        for (p,q),v,w in data:
            a,b=conj(p,X[0]),conj(q,X[1])
            c,d=conj(pairval(Y,v),a),conj(pairval(Y,w),b)
            ans.append(mul[mul[a][b]][inv[mul[c][d]]])
        return tuple(ans)
    def gates(z,t):
        a=hit[mul[z][t]]
        b=hit[t]
        args=[mul[h][inv[g]] for g,h in zip(a,b)]
        return (a, hit[args[0]] if args[0] else None, hit[args[1]] if args[1] else None)
    zero=(0,0)
    for _ in range(100):
        data=[gates(z,rng.choice([t for t in I if t and t!=inv[z]])) for z in Z]
        assert gate(data,Z,Z)==Z
        for X in product(I,repeat=2):
            assert gate(data,zero,X)==zero==gate(data,X,zero)
            stat['absorbing_pair_checks']+=2
        # No assumptions on the values at the other input.
        for x in (False,True):
            for y in (False,True):
                z=gate(data,Z if x else zero,Z if y else zero)
                assert z==(Z if x and y else zero)
                assert tuple(mul[u][inv[v]] for u,v in zip(Z,z))==(zero if x and y else Z)
                stat['and_not_pairs']+=1
        junk=[((r(),r()),(r(),r()),(r(),r())) for _ in Z]
        assert gate(junk,zero,(r(),r()))==zero==gate(junk,(r(),r()),zero)
        stat['arbitrary_formula_checks']+=2
    # Conjugates of one error suffice to reach every inverse target.
    for z in range(1,60):
        visited={0}
        while True:
            w=visited | {mul[t][u] for t in visited for u in classes[z]}
            if len(w)==len(visited):break
            visited=w
        assert len(visited)==60
        stat['nontrivial_normal_closures']+=1
    for z in range(1,60):
        assert pairval(Z,hit[z])==z
        stat['class_product_targets']+=1

def mixed_coefficients():
    # c=(1 2 3 4 5). For g in A5 the element x=g^10 has order 3
    # or 1, and x c x c^{-1} has order dividing 10. Exhaustively
    # checked below. Square (g^10 c g^10 c^{-1})^10 and rotate
    # one g to the end. The resulting law has L=400=1 (mod 3).
    c=idx[(1,2,3,4,0)]
    for g in I:
        x=power(g,10)
        assert power(prod((x,c,x,inv[c])),10)==0
    a=([0]*9+[c]+[0]*9+[inv[c]])*20
    a=a[1:]+a[:1]
    assert a[-1]==0 and len(a)%3==1 and len(a)==400
    for g in I:
        assert prod(mul[g][y] for y in a)==0
        assert inverse_template(a,g)==inv[g]
        stat['explicit_mixed_law']+=1
    return a
def inverse_template(C,x):
    v=C[0]
    for z in C[1:]:v=mul[mul[v][x]][z]
    return v
def combine(A,B,x):
    aa=inverse_template(A,0)
    bx=inverse_template(B,x)
    y=inverse_template(A,mul[bx][x])
    z=inverse_template(B,mul[x][aa])
    return mul[y][z]
def merged(A,B):
    return [combine(A,B,x) for x in I]

def check_merge(C):
    for _ in range(25):
        d=r()
        A=[conj(d,v) for v in C]
        B=[r() for v in C]
        assert merged(A,B)==inv==merged(B,A)
        stat['one_good_template_checks']+=120
        # Removing the trailing A(1) correction should genuinely break a test.
        x=r()
        bad=mul[inverse_template(B,mul[inverse_template(A,x)][x])][inverse_template(A,x)]
        stat['bad_merge_control_detected']+=bad!=inv[x]

def coloring(w,delta,p):
    c={}
    for i in range(w):
        if i in c:continue
        for j in range(p):
            k=(i+j*delta)%w
            assert k not in c
            c[k]=j%2 if j<p-1 else 2
    assert len(c)==w and all(c[i]!=c[(i+delta)%w] for i in range(w))
    return c

def check_segments(C):
    for ell,e,h in ((3,0,3),(3,1,9),(3,1,45),(3,2,27),(5,1,75),(7,0,21),(7,1,49),(11,0,77)):
        w=ell**(e+1)
        for seed in range(5):
            v=rng.choice([z for z in I if order(z)==5])
            scalar=83**(2+seed)
            assert gcd(scalar,h)==1
            f=[scalar*ell**e*(1+ell*i) for i in range(14)]
            delta=scalar*ell**e
            color=coloring(w,delta,ell)
            u=rng.randrange(1,31*h)
            # Column values have already been shifted to their absolute
            # positions in a row. Unknown fixed products before, inside,
            # and after the segment need not commute.
            prefix=[r() for _ in range(h)]
            gaps=[[r() for j in range(h)] for _ in range(len(f)+1)]
            tail=[r() for _ in range(h)]
            B=[prod([prefix[s]]+[A[s] for A in gaps]+[tail[s]]) for s in range(h)]
            def D(t,z,s,wrong=False):
                a=prefix[s]
                for i,off in enumerate([0]+f):
                    e1,j=divmod(s+u+off,h)
                    if color[j%w]==t or (wrong and i==1):
                        a=mul[a][conj(power(v,e1),z)]
                    a=mul[a][gaps[i][s]]
                return mul[a][tail[s]]
            for s in range(h):
                t=color[(s+u)%w]
                X=mul[prefix[s]][power(v,(s+u)//h)]
                assert D(t,0,s)==B[s]
                for z in I:
                    normalized=mul[D(t,z,s)][inv[B[s]]]
                    assert normalized==conj(X,z)
                    stat['twisted_response_checks']+=1
                stat['bad_color_control_detected']+=D(t,cycles[0],s,True)!=D(t,cycles[0],s)
                if s not in {next(j for j in range(h) if color[(j+u)%w]==i) for i in range(3)}:continue
                # Assemble all three candidate tuples and refresh the fixed
                # signed constants via length-two names C_i=(C_i b)b^{-1}.
                # Wrong candidates are evaluated as they stand.
                candidates=[]
                for k in range(3):
                    val={z:D(k,z,s) for z in set(C)}
                    zprod=prod(val[x] for x in C[:-1])
                    names=[mul[val[x]][zprod] for x in C]
                    if k==t:
                        assert names==[conj(X,x) for x in C]
                    candidates.append([inverse_template(names,x) for x in I])
                assert candidates[t]==inv
                b=r()
                def rebuild(cand):return [mul[mul[x][b]][cand[b]] for x in C]
                a,b1,b2=candidates
                ab=merged(rebuild(a),rebuild(b1))
                abc=merged(rebuild(ab),rebuild(b2))
                assert abc==inv
                stat['merged_three_color_inverses']+=60
                stat['arbitrary_failed_candidates']+=sum(z!=inv for z in candidates)
def check_root():
    # Independent evaluation of the cyclic-shift row root with nontrivial drift.
    for h in (1,2,3,4,5,7,9):
        for _ in range(10):
            v=r()
            tau=rng.randrange(1,600)
            P=rng.choice([11,13,17])
            W=[r() for _ in range(h)]
            def shift(Y,t):
                return [conj(power(v,(i+t*tau)//h),Y[(i+t*tau)%h]) for i in range(h)]
            def pm(X,Y):return [mul[x][y] for x,y in zip(X,Y)]
            def pws(X,t):return [power(x,t) for x in X]
            e=pow(P,-1,h*60**2)
            u,l=divmod(e,h)
            E=[[0]*h]
            for i in range(h):E.append(pm(E[-1],shift(W,P*i)))
            c=[power(v,tau)]*h
            Z=pm(pm(pws(pm(E[h],pws(c,P)),u),E[l]),pws(c,-P*u))
            X=[0]*h
            for j in range(P):X=pm(X,shift(Z,j))
            assert X==W
            stat['cyclic_row_roots']+=1

def check_slot(C):
    alphas=[0]
    for x in C:alphas.append(mul[alphas[-1]][x])
    assert not alphas[-1]
    # The two relevant coordinates at each leaf of the signed isolation tree.
    for z in cycles:
        for x in I:
            u=prod(conj(a,x) for a in alphas[:-1])
            assert u==0 and power(z,len(C))==z
            stat['signed_isolation_leaves']+=1
    assert set(cycles)<={comm(x,y) for x in cycles for y in cycles}

if __name__=='__main__':
    check_pair_formula()
    C=mixed_coefficients()
    check_merge(C)
    check_segments(C)
    check_root()
    check_slot(C)
    assert stat['bad_color_control_detected'] and stat['bad_merge_control_detected']
    print(json.dumps(dict(sorted(stat.items())),indent=2))
