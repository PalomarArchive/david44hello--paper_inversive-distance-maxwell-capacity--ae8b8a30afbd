#!/usr/bin/env python3
"""Spatial capacity numerical supplement."""
# version 1.00 - Fast deterministic CPU replay, optional ball arithmetic, outputs no personal metadata.
import argparse, json, math, os, sys, time, subprocess
from pathlib import Path
for variable in ['OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','BLIS_NUM_THREADS','VECLIB_MAXIMUM_THREADS']:
    os.environ[variable]='1'
import numpy as np
import cartesian as cc
import maxwell as wave
import evaluator as layout

ROOT=Path(__file__).resolve().parent


def read(name):
    return json.loads((ROOT/'reference'/name).read_text())


def traces():
    errors=[]
    for kk in [1.,3.,math.pi]:
        aa,wa,ta,pa=cc.make_sphere_quadrature(-1.25,1.,8,17)
        bb,wb,tb,pb=cc.make_sphere_quadrature(+1.25,1.,8,17)
        matrix=cc.dyadic_green_3d(bb,aa,kk)
        matrix*=np.sqrt(np.repeat(wb,3)[:,None]*np.repeat(wa,3)[None,:])
        tangent=cc.project_tangential(matrix,tb,pb,ta,pa)
        for restricted,direct in [(False,matrix),(True,tangent)]:
            blocks=wave.axial_blocks((1.,1.),(1.,1.),2.5,kk,(8,0,17,8),restricted)
            fft=wave.angular_spectrum(blocks,wave.reference)
            values=wave.reference(direct)
            errors.append(float(abs(fft-values).max()))
            assert np.isclose(wave.waterfill(fft,1e4)[0],cc.kkt_waterfill(values,1e4)[0],rtol=1e-10)
    assert max(errors)<1e-12
    print('PASS full and tangential sphere tests including pi, max error',max(errors))


def relay():
    labels={'local_dielectric_12':'dielectric','local_plasmonic_m2':'plasmonic','nonlocal_mirror':'swap_0.2'}
    reference=read('sweep.json')
    rows=cc.module3_passive_relay_cleanroom()['results']
    errors=[]
    for row in rows:
        match,=[ref for ref in reference['relay'] if ref['grid']==row['n_axis'] and ref['gap']==.25 and ref['k']==3]
        for idx in (2,4,6):
            pp=str(reference['powers'][idx])
            pairs=[(row['vacuum_caps'][pp],match['vacuum']['capacity'][idx][0])]
            for name,original in labels.items():
                pairs.append((row['responses'][name]['full_caps'][pp],match['responses'][original]['full']['capacity'][idx][0]))
            errors.extend(abs(aa-bb)/aa for aa,bb in pairs)
    assert max(errors)<1e-7
    print('PASS two relay grids, relative capacity discrepancy',max(errors))


def remaining():
    geom=cc.module2_anisotropic_ellipsoid_curvature()
    cross,mid,aligned=geom['rows']
    assert cross['sqrt_det_H']>mid['sqrt_det_H']>aligned['sqrt_det_H']
    assert aligned['cap_1e12']>cross['cap_1e12'] and geom['aligned_90_beats_crossed_0_at_1e24']
    print('PASS triaxial curvature and finite examples',cross['cap_1e12'],aligned['cap_1e12'])
    report=cc.module5_multirelay_gravity_and_cd_seed()
    assert report['multirelay_5path_rel_err']<1e-12
    assert report['gravity_1_over_l_plus_3_max_err']<1e-12
    print('PASS two-relay elimination, gravity radial factor, finite array seed')
    assert cc.module6_adversarial_negative_controls()['all_4_negative_controls_triggered']
    print('PASS four negative controls')
    layout.tests()
    for name,record in read('control.json').items():
        winner=record['winner']
        value=layout.evaluate(winner['design'])
        assert abs(value-winner['score'])<1e-9
        print('PASS finite array',name,value)


def arb_checks():
    import tempfile
    from flint import arb
    with tempfile.TemporaryDirectory() as tmp:
        for script in ['certify.py','gravity_check.py']:
            subprocess.run([sys.executable,str(ROOT/script),'--test'],cwd=tmp,check=True)
        def compare(aa,bb):
            if isinstance(aa,dict):
                assert aa.keys()==bb.keys()
                for key in aa:
                    compare(aa[key],bb[key])
            elif isinstance(aa,list):
                assert len(aa)==len(bb)
                for left,right in zip(aa,bb):
                    compare(left,right)
            elif isinstance(aa,str) and aa.startswith('['):
                assert arb(aa).overlaps(arb(bb))
            else:
                assert aa==bb
        for file in ('certs.json','gravity.json'):
            compare(json.loads((Path(tmp)/file).read_text()),read(file))
        print('PASS interval overlap with both references')


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    parser=argparse.ArgumentParser()
    parser.add_argument('--arb',action='store_true')
    args=parser.parse_args()
    started=time.monotonic()
    wave.test()
    traces()
    relay()
    remaining()
    if args.arb:
        arb_checks()
    print('ALL PASS',round(time.monotonic()-started,2),'seconds')


if __name__=='__main__':
    main()
