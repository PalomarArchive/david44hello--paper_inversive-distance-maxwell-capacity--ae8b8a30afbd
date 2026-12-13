#!/usr/bin/env python3
"""Spatial capacity numerical supplement, benchmark."""
# version 1.00 - Compare diagonal and dense reciprocal responses using the same starts and paired layout moves.
import argparse, json, os
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import numpy as np
from threadpoolctl import threadpool_limits
import evaluator as ev


def gradient(proposal):
    aa=ev.sites(-2.25)[proposal['a']]
    bb=ev.sites(2.25)[proposal['b']]
    cc=ev.sites(0.)[proposal['c']]
    response=np.linalg.inv(np.array(proposal['r'])-1j*ev.LOSS*np.eye(ev.DIM)-ev.green(cc,cc,True))
    left=ev.green(bb,cc)@response
    right=response@ev.green(cc,aa)
    channel=ev.green(bb,aa)+left@ev.green(cc,aa)
    uu,ss,vh=np.linalg.svd(channel)
    noise=1/ss**2
    level=np.min((ev.POWER+np.cumsum(noise))/np.arange(1,ev.DIM+1))
    power=np.maximum(level-noise,0.)
    weight=(uu*(power*ss/(1+power*ss**2)))@vh
    raw=-(right@weight.conj().T@left).real
    return raw+raw.T


def project(matrix,local):
    if local:
        values=np.diag(matrix).reshape(-1,3).mean(axis=1)
        return np.diag(np.repeat(np.clip(values,-.749,.749),3))
    values,axes=np.linalg.eigh(matrix)
    projection=(axes*np.clip(values,-.749,.749))@axes.T
    return (projection+projection.T)/2


def run(args):
    seed,local=args
    rng=np.random.default_rng(seed)
    prop=ev.seed()
    if seed:
        for key in 'abc':
            prop[key]=rng.choice(ev.SITES,size=8,replace=False).tolist()
    value=ev.evaluate(prop)
    initial=value
    step=.03
    for tick in range(400):
        if tick%2==0:
            change=gradient(prop)
            guess=project(np.array(prop['r'])+step*change,local)
            trial={**prop,'r':guess.tolist()}
        else:
            key=rng.choice(list('abc'))
            replacement=list(prop[key])
            unused=sorted(set(range(ev.SITES))-set(replacement))
            replacement[rng.integers(8)]=int(rng.choice(unused))
            trial={**prop,str(key):replacement}
        score=ev.evaluate(trial)
        assert score>0
        if tick%2==0:
            step=np.clip(step*(1.2 if score>value else .5),.00001,.1)
        if score>value:
            prop,value=trial,score
    return dict(seed=seed,local=local,initial=initial,**ev.metrics(prop),design=prop)


def test():
    base=ev.seed()
    direction=gradient(base)
    direction/=np.linalg.norm(direction)
    at=lambda step:ev.evaluate({**base,'r':(direction*step).tolist()})
    numerical=(at(1e-6)-at(-1e-6))/2e-6
    exact=np.sum(gradient(base)*direction)
    assert np.isclose(numerical,exact,rtol=2e-6)
    print('Directional derivative agreement',numerical,exact)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--test',required=True,action='store_true')
    parser.parse_args()
    test()
    tasks=[(seed,local) for seed in range(16) for local in (False,True)]
    with threadpool_limits(limits=1),ProcessPoolExecutor(int(os.environ.get('REPLAY_WORKERS','2'))) as pool:
        results=list(pool.map(run,tasks))
    final={}
    for label,local in [('isotropic',True),('dense',False)]:
        cases=[case for case in results if case['local']==local]
        winner=max(cases,key=lambda x:x['score'])
        assert ev.evaluate(winner['design'])==winner['score'] or np.isclose(ev.evaluate(winner['design']),winner['score'],atol=1e-9,rtol=0)
        final[label]=dict(winner=winner,all_scores=[case['score'] for case in cases])
        print(label,winner['seed'],winner['score'],winner['vacuum'])
    Path('control.tmp').write_text(json.dumps(final,allow_nan=False))
    Path('control.tmp').replace('control.json')


if __name__=='__main__':
    main()
