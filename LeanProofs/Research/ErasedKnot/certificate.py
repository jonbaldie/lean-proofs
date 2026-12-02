"""Rational upper certificate for the marked-sibling insertion bound. Python 3."""
from fractions import Fraction as Q
from functools import lru_cache

T = Q(5411, 20000)  # subtracted single-gap entropy
E = Q(1, 2000)      # subtracted live sibling mass
LIMIT = (2-T)/Q(24939, 10000)

@lru_cache(None)
def mantissa(x):
    assert 1 <= x <= 2
    z = (x-1)/(x+1)
    # log(x)=2 sum z^(2j+1)/(2j+1); bound remainder geometrically.
    s = 2*sum(z**(2*j+1)/(2*j+1) for j in range(14))
    return s, s+2*z**29/(29*(1-z*z))

@lru_cache(None)
def logs(x):
    assert x>0
    y,k=x,0
    while y<1: y*=2; k-=1
    while y>2: y/=2; k+=1
    a,b=mantissa(y); u,v=mantissa(Q(2))
    l=a+min(k*u,k*v); h=b+max(k*u,k*v)
    scale=10**12
    return Q((l*scale)//1,scale), -Q(((-h)*scale)//1,scale)

@lru_cache(None)
def lower(x): return -x*logs(x)[1] if x else Q(0)


def bound(v):
    # Vectors of function arguments at the three triangle vertices.
    a,b=zip(*v); g=tuple(x+y for x,y in v)
    hi=[Q(0)]*3
    for X,c in [(tuple(1-x for x in a),1),(tuple(1-y for y in b),1),(g,1+T)]:
        m=(min(X)+max(X))/2
        if not m: continue
        # Tangent to -x log x at m: m - (1+log m)x.
        slope=-1-logs(m)[0]
        for j,x in enumerate(X): hi[j]+=c*(m+slope*x)
    for X in (a,b):
        l,h=min(X),max(X); u,w=lower(l),lower(h)
        for j,x in enumerate(X): hi[j]-=T*(u if l==h else u+(w-u)*(x-l)/(h-l))
    # The triangle is sorted (a <= b). A lost mark weighs at most g,
    # and requires g <= 10/19 in pre-insertion maximum-pair units.
    if 19*min(g)<=10:
        for j in range(3): hi[j]+=E*g[j]
    if all(10*x>9*y for x,y in v):
        for j in range(3): hi[j]-=E*a[j]
    return max(hi)


def mid(p,q): return tuple((x+y)/2 for x,y in zip(p,q))


def certify():
    work=[(((Q(0),Q(0)),(Q(0),Q(1)),(Q(1,2),Q(1,2))),0)]
    leaves=depth=0; worst=Q(0)
    while work:
        v,d=work.pop(); B=bound(v)
        if B<=LIMIT:
            leaves+=1; depth=max(depth,d); worst=max(worst,B); continue
        assert d<24, (v,float(B))
        a,b,c=v; p,q,r=mid(a,b),mid(b,c),mid(c,a)
        work.extend((t,d+1) for t in ((a,p,r),(p,b,q),(r,q,c),(p,q,r)))
    print(f'{leaves} terminal triangles; depth {depth}; max upper bound {worst}; target {LIMIT}')

if __name__=='__main__': certify()
