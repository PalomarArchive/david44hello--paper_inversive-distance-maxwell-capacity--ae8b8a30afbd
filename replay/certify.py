#!/usr/bin/env python3
"""Spatial capacity numerical supplement, certify."""
# version 1.00 - Directed enclosures and analytic remainders with an independent axial identity.
import argparse, json, os
from pathlib import Path
from math import factorial as fac
from concurrent.futures import ProcessPoolExecutor
from flint import arb, acb, ctx

BITS=512
IUNIT=acb(0,1)


def enclosure(value):
    return value.str(27)


def check_zero(value,tol='1e-64'):
    if not value.contains(0) or not abs(value)<arb(tol):
        raise ArithmeticError(str(value))


def bessel(order,x):
    # Independent recurrence at a positive real argument.
    jj,yy=x.sin()/x,-x.cos()/x
    if order==0:
        return jj,yy
    next_j,next_y=jj/x- x.cos()/x,yy/x-x.sin()/x
    for degree in range(1,order):
        factor=(2*degree+1)/x
        jj,next_j=next_j,factor*next_j-jj
        yy,next_y=next_y,factor*next_y-yy
    return next_j,next_y


def axial(degree,ka,kb,kd):
    # m=0, second degree zero. Two independent evaluations of the full contour.
    jj=bessel(degree,ka)[0]
    jj0=bessel(0,kb)[0]
    regular,irregular=bessel(degree,kd)
    result=IUNIT*arb(2*degree+1).sqrt()*jj*jj0*(regular+IUNIT*irregular)
    integral=acb(0)
    for q in range(degree//2+1):
        power=degree-2*q
        coefficient=arb(fac(2*degree-2*q))/(2**degree*fac(q)*fac(degree-q)*fac(power))
        poly=sum((-IUNIT*kd)**entry/fac(entry) for entry in range(power+1))
        integral+=coefficient*fac(power)*poly/kd**(power+1)
    integral*=arb(2*degree+1).sqrt()*jj*jj0*(IUNIT*kd).exp()
    check_zero(integral-result)
    return enclosure(abs(integral-result))


def kelvin(aa,bb,dd):
    coeff=dd**2+aa**2-bb**2
    pole=(coeff+(coeff**2-4*dd**2*aa**2).sqrt())/(2*dd)
    assert dd-bb<pole<dd
    check_zero(-pole/(pole**2-aa**2)-(dd-pole)/((dd-pole)**2-bb**2))
    ratio=aa/(pole**2-aa**2)*(bb**2-(dd-pole)**2)/bb
    hh=((dd**2-aa**2-bb**2)/(2*aa*bb)).acosh()
    check_zero(ratio-(-hh).exp())
    return hh


def norm_bounds(kr):
    # Common U and inverse bound uses (m+j)/(2m+1) ≤ (1+j)/3.
    xval=kr**2
    cutoff=int(4*float(xval))+40
    def entry(j):
        return (xval*(1+j)/3)**j/(fac(j)*arb(fac(2*j)).sqrt())
    ratio=arb(1).exp()*xval/(3*(cutoff+1))
    assert ratio<arb('.5')
    partial=sum(entry(j) for j in range(cutoff))
    upper=partial+entry(cutoff)/(1-ratio)
    return dict(T=enclosure((xval/4).exp()),Tinv=enclosure((1+(xval/2).exp())/2),
                U_and_inverse=enclosure(upper),last_ratio_bound=enclosure(ratio),cutoff=cutoff)


def passive(k,radius):
    diameter=2*radius
    bound=1/k**2+3*diameter**2/4+k*diameter**3/9
    alpha=1/(10*bound)
    neumann=3*alpha*bound/2
    margin=alpha/2-(3*alpha/2)**2*bound
    assert margin>0 and neumann<1
    return dict(S_bound=enclosure(bound),alpha=enclosure(alpha),neumann=enclosure(neumann),
                first_margin=enclosure(margin),chi_margin=enclosure(margin/(1+neumann)**2))


def one(case):
    ctx.prec=BITS
    aa,bb,dd,kk=[arb(x) if x!='pi' else arb.pi() for x in case]
    hh=kelvin(aa,bb,dd)
    errors=[axial(ell,kk*aa,kk*bb,kk*dd) for ell in range(13)]
    if case[3]=='pi' and case[0]=='1':
        check_zero(bessel(0,kk*aa)[0])
    return dict(case=case,h=enclosure(hh),T_a=norm_bounds(kk*aa),T_b=norm_bounds(kk*bb),
                passive=passive(kk,aa),m0_errors=errors)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--test',required=True,action='store_true')
    parser.parse_args()
    cases=[(*radii,kk) for radii in [('1','1','2.5'),('1','.7','2.3'),('1','1','3.2'),('3','.7','4.1')]
           for kk in ['.05','1','3','pi','10']]
    with ProcessPoolExecutor(max_workers=int(os.environ.get('REPLAY_WORKERS','2'))) as pool:
        rows=list(pool.map(one,cases))
    Path('certs.tmp').write_text(json.dumps(dict(bits=BITS,cases=rows),indent=2))
    Path('certs.tmp').replace('certs.json')
    print('PASS',len(rows),'geometries and frequencies',13*len(rows),'m=0 dual evaluations')


if __name__=='__main__':
    main()
