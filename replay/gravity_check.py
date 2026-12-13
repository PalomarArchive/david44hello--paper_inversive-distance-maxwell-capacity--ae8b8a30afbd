#!/usr/bin/env python3
"""Spatial capacity numerical supplement, gravity check."""
# version 1.00 - Nonaxial analytic modes in a disjoint geometry and rational radial factors.
import argparse, json, os
from pathlib import Path
from fractions import Fraction
from concurrent.futures import ProcessPoolExecutor
from math import comb
from flint import arb,ctx


def one(item):
    ctx.prec=384
    (aa,bb,dd),degree=item
    a,b,d=map(arb,(aa,bb,dd))
    delta=d*d+a*a-b*b
    pole=(delta+(delta*delta-4*a*a*d*d).sqrt())/(2*d)
    center=-pole/(pole*pole-a*a)
    inner=a/(pole*pole-a*a)
    outer=b/(b*b-(d-pole)**2)
    assert -center>inner and outer>inner
    # A real sectoral harmonic Re[(u_x+i u_y)^l] has supremum 1.
    # Inverted unit-measure perturbation on the shell vs radius^2 d(radius) in the volume.
    # In the original coordinates the perturbation is multiplied by |x'|^3/(4π inner²)
    # on the surface and |x'|^5/(4π inner³) throughout the solid.
    factor_s=(-center+inner)**3/(4*arb.pi()*inner**2)
    factor_v=(-center+inner)**5/(4*arb.pi()*inner**3)
    base_s=1/(4*arb.pi()*a**2)
    base_v=3/(4*arb.pi()*a**3)
    amplitude=1/(2*(factor_s/base_s+factor_v/base_v))
    assert amplitude>0 and amplitude*factor_s<base_s/2 and amplitude*factor_v<base_v/2
    # Cross-check radial integral after the substitution r = 1−u without interval cancellation.
    radial=sum(Fraction((-1)**j*comb(degree+2,j),j+1) for j in range(degree+3))
    assert radial==Fraction(1,degree+3)
    # Receiver is the inverse of a point on the transformed equator along +x.
    # Along the original receptor normal, inversion maps displacement to the negative radial direction.
    distance=(outer**2+center**2).sqrt()
    field=amplitude*distance**2*(inner/outer)**degree/((2*degree+1)*outer)
    derivative=field*((degree+1)*distance/outer-outer/distance)
    assert derivative>0
    assert not (derivative/(degree+2)-derivative/(degree+3)).contains(0)
    return dict(geometry=item[0],degree=degree,amplitude=amplitude.str(24),
                absolute_derivative=derivative.str(24),ratio=str(radial))


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--test',action='store_true',required=True)
    parser.parse_args()
    args=[(geom,degree) for geom in [('1','1','2.2'),('1','2','4'),('3','.7','4.1')]
          for degree in range(2,65)]
    with ProcessPoolExecutor(int(os.environ.get('REPLAY_WORKERS','2'))) as pool:
        rows=list(pool.map(one,args))
    Path('gravity.tmp').write_text(json.dumps(rows,indent=2))
    Path('gravity.tmp').replace('gravity.json')
    print('PASS',len(rows),'nonzero shell derivative enclosures, density slack and exact radial ratios')


if __name__=='__main__':
    main()
