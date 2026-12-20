"""Exact check of the bisection inequality, using no floating-point comparisons.

Each leaf is a proof over an entire tetrahedron. A polynomial in the four
nonnegative barycentric coordinates with nonnegative coefficients is nonnegative
on the whole tetrahedron. Degree is homogeneous, so Bernstein normalization
factors are unnecessary. The checker reconstructs the subdivisions, polynomials
and all sign and strictness conditions from scratch, using only Python integers.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd, lcm
from pathlib import Path
import hashlib
import json
import sys
import r3_upper_check as rounding

if not __debug__:
    raise RuntimeError("Enable assertions")

HERE = Path(__file__).resolve().parent
C = F(67099,1000000)
D = 3*C.denominator
CD = int(C*D)
# In every product the total degree is <= 24. Pack each of four exponents
# into five bits. Adding exponent keys thus never produces a carry.
VAR = (1, 1<<5, 1<<10, 1<<15)
MAX_DEGREE = 24


class Poly:
    __slots__ = ("d","p")
    def __init__(self, degree, p):
        assert 0 <= degree <= MAX_DEGREE
        self.d, self.p = degree, p

    def __neg__(self):
        return Poly(self.d,{u:-v for u,v in self.p.items()})

    def __add__(self, other):
        assert self.d == other.d
        p = self.p.copy()
        for k,v in other.p.items():
            p[k] = p.get(k,0)+v
        return Poly(self.d,p)

    def __sub__(self, other):
        assert self.d == other.d
        p = self.p.copy()
        for k,v in other.p.items():
            p[k] = p.get(k,0)-v
        return Poly(self.d,p)

    def __mul__(self, other):
        if isinstance(other,int):
            return Poly(self.d,{k:v*other for k,v in self.p.items()} if other else {})
        a,b = self.p,other.p
        if len(a)>len(b):
            a,b=b,a
        p={}
        items=tuple((k,v) for k,v in b.items() if v)
        for u,x in a.items():
            if x:
                for v,y in items:
                    w=u+v
                    p[w]=p.get(w,0)+x*y
        return Poly(self.d+other.d,p)

    __rmul__ = __mul__

    def nonnegative(self):
        return all(x>=0 for x in self.p.values())

    def strict(self):
        return all(self.p.get(self.d*x,0)>0 for x in VAR)

    def divide_exact(self,t):
        assert t>0 and all(x%t==0 for x in self.p.values())
        return Poly(self.d,{k:x//t for k,x in self.p.items() if x})


def scale(row, x):
    return tuple(y*x for y in row)


def add(lhs, rhs):
    assert len(lhs)==len(rhs)
    return tuple(a+b for a,b in zip(lhs,rhs))


def primitive(row):
    g=gcd(*(x for component in row for x in component.p.values()))
    assert g>0
    return tuple(comp.divide_exact(g) for comp in row)


class Ledger:
    def __init__(self):
        self.leaves=self.mixed=self.max_depth=self.checks=self.coefficients=0
        self.max_degree=0
        self.methods=Counter()
        self.types=Counter()
        self.pairs=Counter()
        self.cases=Counter()
        self.rules=Counter()

    def prove(self,p,rule):
        assert p.nonnegative(),(rule,p.d,min(p.p.values()))
        self.rules[rule]+=1
        self.max_degree=max(self.max_degree,p.d)
        self.checks+=1
        self.coefficients+=len(p.p)


class Leaf:
    def __init__(self,coords,typ,stats):
        # coords are rational vertices. A common multiplier drops all
        # denominators while preserving signs of homogeneous polynomials.
        L=lcm(*(x.denominator for v in coords for x in v))
        xs=[Poly(1,{VAR[j]:int(v[i]*L) for j,v in enumerate(coords) if v[i]})
            for i in range(4)]
        u,v,w,t=xs
        self.half=u+v+w+t
        self.N=self.half*2
        self.large=bool(typ&2)
        self.indep=bool(typ&1)
        if self.large:
            self.b,self.c,self.e=u,v+w,w
        else:
            self.b,self.c,self.e=u+v,v+w+t,t
        self.a=self.N-self.b-self.c
        self.d=self.N-self.c
        self.r=self.half-self.c
        self.y=self.c-self.e
        self.y0=0*self.N if self.large else self.half-self.a
        self.P,self.R=(self.a,self.b) if self.indep else (self.b,self.a)
        self.cost=CD*self.N*self.N
        self.stats=stats
        self.memo={}

    def g(self,x,t):
        q=t if self.indep else x
        return q*q

    def left(self,y):
        m=self.half-y
        z=0*m
        return (D*m*y-self.cost,D*self.g(m,z),z*z,D*y*y),m*y,z

    def right(self,y):
        m=self.half-y
        n=self.a-m
        e=self.c-y
        return (D*(n+self.b)*e-self.cost,D*self.g(n,self.b),D*n*self.b,
                D*(e*e-2*e*self.c)),m*e,e

    def other(self):
        b,r,c,a=self.b,self.r,self.c,self.a
        z=0*b
        return (b*(D*r*c-self.cost),D*b*self.g(z,r),z*z*z,
                D*c*c*(b-2*r)),r*c*a,r*c

    def row(self,i):
        if i in self.memo:
            return self.memo[i]
        assert 0<=i<20
        j=i%10
        assert not (self.large and j in (7,8))
        a,b,c,y,y0=self.a,self.b,self.c,self.y,self.y0
        if j==0:
            q=(D*self.d*c-4*self.cost,D*self.R*self.R,D*a*b,-D*c*c)
            k=c
        elif j in (1,2):
            assert i==j
            q,_,k=self.left(y if j==1 else c)
        elif j==3:
            A,_,_=self.left(y)
            B,_,_=self.right(y)
            q=add(scale(A,self.e),scale(B,y))
            k=self.e*y
        elif j in (4,5,6,7,8):
            A,l,_=self.left(y if j in (4,7) else c)
            B,r,qk=self.other() if j in (7,8) else self.right(y if j==5 else y0)
            q=add(scale(A,r),scale(B,l))
            k=qk*l
        else:
            (L,G,H,Z),mu,k=self.right(y0)
            q=L+D*mu,G,H,Z
        if i>=10:
            self.stats.prove(self.N-3*c,"triangle_domain")
            L,G,H,Z=q
            f=(D//3)*k*(self.N-3*c)
            q=L+f,G,H,Z-4*f
        assert all(x.d==q[0].d for x in q)
        self.memo[i]=q
        return q

    def pair(self,i,j):
        # All returned rows carry the same multiplier 3*D^2 and are
        # required to be strictly positive under a failing path.
        self.stats.pairs[f"{i},{j}"]+=1
        if i==-3:
            assert j>=0
            return scale(self.row(j),3*D)
        if i<0:
            assert i==-1 and j>=0
            L,G,H,Z=self.row(j)
            self.stats.prove(-Z,"Z_nonpositive")
            return scale((L,G,H,Z*0),3*D)
        if j<0:
            assert j==-2
            L,G,H,Z=self.row(i)
            self.stats.prove(Z,"Z_nonnegative")
            return scale((3*L+Z,3*G,3*H,0*Z),D)
        row1,row2=self.row(i),self.row(j)
        lo,hi=row1[3],-row2[3]
        self.stats.prove(lo,"Z_nonnegative")
        self.stats.prove(hi,"Z_nonpositive")
        # These explicit coefficients are positive throughout the open
        # path. Otherwise require positivity at all four simplex vertices.
        result=add(scale(row1,hi),scale(row2,lo))
        assert all(x==0 for x in result[3].p.values())
        return scale(result,3)

    def support(self,L,G,H,method):
        # Coefficients G,H are nonnegative by the construction and the
        # row sign checks. All row multipliers and normalizations are positive.
        prove=self.stats.prove
        corner=-L-H
        prove(corner,"corner")
        if method==0:
            prove(4*corner-G,"box")
            return
        P,R=self.P,self.R
        if method in (1,2):
            # theta = 1. The second variable is k = 1-h.
            A,B2,F0,E=4*R*R,2*P*R,0*R*R,P*(P+R)
            K=A*P*R
        else:
            assert method in (3,4)
            # theta = 1/2. Multiply the whole ellipse by eight.
            A,B2,F0,E=36*R*R,12*P*R,R*R,4*P*P+8*P*R
            K=8*A*P*R
        M=2*B2-F0
        line=E*G-M*H
        if method in (1,3):
            prove(-line,"tangent")
            return
        md=(E*(F0-B2))*G-(A*E-B2*M)*H
        prod=K*corner
        prove(2*prod-md,"ellipse_sign")
        prove(4*(prod-md)*corner-line*line,"ellipse_discriminant")

    def verify(self,record):
        assert len(record) in (3,6) and all(type(x) is int for x in record)
        method,i,j=record[:3]
        assert 0<=method<=4
        self.stats.methods[method]+=1
        q=self.pair(i,j)
        if len(record)==6:
            self.stats.mixed+=1
            u,v,k=record[3:]
            q2=self.pair(u,v)
            while q[0].d<q2[0].d:
                q=scale(q,self.N)
            while q2[0].d<q[0].d:
                q2=scale(q2,self.N)
            exponent,t=divmod(k,16)
            ratio=F(16+t,16)*F(2)**exponent
            assert ratio>0
            q=add(scale(q,ratio.denominator),scale(q2,ratio.numerator))
        L,G,H,Z=primitive(q)
        self.support(L,G,H,method)
        if any(Z.p.values()):
            assert i==-3 or len(record)==6 and record[3]==-3
            self.support(3*L+Z,3*G,3*H,method)


def walk(tree,tetrahedron,typ,stats,depth=0):
    assert type(tree) is list and len(tree) in (3,6)
    if type(tree[1]) is int:
        stats.leaves+=1
        stats.max_depth=max(depth,stats.max_depth)
        stats.types[typ]+=1
        stats.cases[typ,tree[0]]+=1
        try:
            Leaf(tetrahedron,typ,stats).verify(tree)
        except Exception as exc:
            raise RuntimeError((stats.leaves,typ,tree,tetrahedron)) from exc
        return
    assert len(tree)==3 and type(tree[0]) is int and 0<=tree[0]<32
    code,left,right=tree
    i,j=divmod(code%16,4)
    assert i!=j
    ratio=F(2,3) if code>=16 else F(1,2)
    midpoint=tuple((1-ratio)*x+ratio*y for x,y in zip(tetrahedron[i],tetrahedron[j]))
    # A cut through the selected edge and the two opposite vertices partitions
    # the parent tetrahedron exactly. Both closed children are certified.
    for node,slot in [(left,i),(right,j)]:
        child=list(tetrahedron)
        child[slot]=midpoint
        walk(node,tuple(child),typ,stats,depth+1)


def verify_tree(path):
    raw=path.read_bytes()
    obj=json.loads(raw)
    assert F(obj["C"])==C and obj["first_type"]==0 and len(obj["trees"])==4
    root=tuple(tuple(F(int(i==j)) for j in range(4)) for i in range(4))
    stats=Ledger()
    for typ,tree in enumerate(obj["trees"]):
        walk(tree,root,typ,stats)
        print(f"Type {typ} passed, {stats.leaves} leaves checked",file=sys.stderr,flush=True)
    assert stats.leaves==obj["leaves"] and stats.max_depth==obj["max_depth"]
    assert stats.mixed==obj["mixed"] and [stats.methods[i] for i in range(5)]==obj["by_method"]
    return dict(sha256=hashlib.sha256(raw).hexdigest(),leaves=stats.leaves,
                mixed=stats.mixed,max_depth=stats.max_depth,by_type=dict(stats.types),
                case_method_counts=[[stats.cases[i,j] for j in range(5)] for i in range(4)],
                polynomial_checks=stats.checks,coefficient_entries=stats.coefficients,
                max_degree=stats.max_degree,checks_by_rule=dict(stats.rules),
                pairs=dict(sorted(stats.pairs.items())))


if __name__=="__main__":
    print(json.dumps(verify_tree(HERE/"r4_tree.json"),indent=2))
