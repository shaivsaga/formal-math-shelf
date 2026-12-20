#!/usr/bin/env python3
"""Replay the original Round 4 checker at an explicit rational C.

By default use exactly its tree language, substituting just the three
module-level constants. Strict replay additionally accounts for every
nonvanishing multiplier used in the contradiction, and checks G,H signs.
No input-dependent changes are made to the on-disk Round 4 code.
"""
import argparse
from collections import Counter
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import resource
import sys
import time
import r4_upper_check as r4

if not __debug__:
    raise RuntimeError('Run without -O')
BASE = r4.Leaf
ORIGINAL = 'faab04fa14d146235bb494083ff1ba11bc3fcd7ca3fe9179cae0fcb06fd5c178'


def configure(bound):
    assert F(1,16) < bound < F(1,12)
    r4.C = bound
    r4.D = 3*bound.denominator
    r4.CD = 3*bound.numerator
    assert F(r4.CD,r4.D)==r4.C


class StrictLeaf(BASE):
    counters = Counter()

    def pair(self,i,j):
        result = super().pair(i,j)
        if i < 0 or j < 0:
            rule = 'single'
        elif i in (1,2):
            # y>0,c>0. Z is y^2 or c^2 before the positive scale.
            rule = 'strict_left'
        elif j in (0,3,9,10,13,19):
            # -c^2, -c*e*y or -e0*(2c-e0), possibly decreased by 4 f.
            rule = 'strict_right'
        else:
            lo = self.row(i)[3]
            hi = -self.row(j)[3]
            # The witness sign can differ from one vertex to the next.
            # For a positive barycentric coordinate, use the corresponding
            # pure power in either sign polynomial (their degrees may differ).
            if all(lo.p.get(lo.d*x,0)>0 or hi.p.get(hi.d*x,0)>0 for x in r4.VAR):
                rule = 'strict_vertex'
            else:
                # For a given support of positive coordinates, a nonnegative
                # polynomial is positive iff some positive monomial survives
                # on that support. Check all 15 possible nonempty supports.
                path=(self.r,self.b,self.e,self.y-self.y0)
                assert all(v.nonnegative() for v in path)
                for mask in range(1,16):
                    missing=sum(31*x for j0,x in enumerate(r4.VAR) if not (mask>>j0)&1)
                    def live(poly):
                        return any(a>0 and (k&missing)==0 for k,a in poly.p.items())
                    if all(live(f) for f in path):
                        assert live(lo) or live(hi),(i,j,mask,'both may vanish on the open path')
                rule='strict_support'
        self.counters[rule] += 1
        return result

    def support(self,L,G,H,method):
        # All base row multipliers are nonnegative on the path.
        assert G.nonnegative() and H.nonnegative(), 'G or H sign'
        self.counters['G_H_checked'] += 1
        super().support(L,G,H,method)


def replay(path,bound,vanilla=False):
    digest=hashlib.sha256(Path(r4.__file__).read_bytes()).hexdigest()
    assert digest==ORIGINAL, 'Unexpected r4_upper_check.py'
    configure(bound)
    StrictLeaf.counters.clear()
    r4.Leaf=BASE if vanilla else StrictLeaf
    try:
        record=r4.verify_tree(path)
    finally:
        r4.Leaf=BASE
    record.update(C=str(bound),original_checker_sha256=digest,
                  strict_replay=not vanilla,strict_counts=dict(StrictLeaf.counters))
    if not vanilla:
        assert sum(StrictLeaf.counters.values())-StrictLeaf.counters['G_H_checked']==record['leaves']+record['mixed']
    return record


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('tree',type=Path)
    parser.add_argument('--C',type=F,help='required unless R5_C_NUM and R5_C_DEN are set')
    parser.add_argument('--vanilla',action='store_true',help='only the original tests')
    args=parser.parse_args()
    if args.C is None:
        import os
        if not all(x in os.environ for x in ('R5_C_NUM','R5_C_DEN')):
            parser.error('supply --C decimal-or-rational')
        args.C=F(int(os.environ['R5_C_NUM']),int(os.environ['R5_C_DEN']))
    start=time.monotonic_ns()
    result=replay(args.tree,args.C,args.vanilla)
    print(json.dumps(result,indent=2))
    print('elapsed_ns',time.monotonic_ns()-start,'peak_rss_KiB',
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,file=sys.stderr)


if __name__=='__main__':
    main()
