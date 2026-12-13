#!/usr/bin/env python3
"""Spatial capacity numerical supplement, evaluator."""
# version 1.00 - Strict validation, three-axis dyadic, radiation reaction, exact water filling in nats.
import json
import sys
import numpy as np

K = 3.0
POWER = 1000.0
LOSS = 0.04
LIMIT = 0.75
PORTS = 8
SITES = 48
DIM = PORTS*3


def sites(center_z):
    index = np.arange(SITES, dtype=float)
    height = 1 - (2*index+1)/SITES
    angle = index * np.pi * (3-np.sqrt(5))
    radial = np.sqrt(1-height**2)
    return np.column_stack((radial*np.cos(angle),radial*np.sin(angle),height+center_z))


def green(obs,src,self_term=False):
    diff=obs[:,None,:]-src[None,:,:]
    radius=np.linalg.norm(diff,axis=-1)
    if self_term:
        np.fill_diagonal(radius,1.)
    if np.min(radius)<=0:
        raise ValueError('coincident points')
    direction=diff/radius[:,:,None]
    outer=direction[:,:,:,None]*direction[:,:,None,:]
    inv=1/(K*radius)
    scalar=np.exp(1j*K*radius)/(4*np.pi*radius)
    aa=scalar*(1+1j*inv-inv**2)
    bb=scalar*(-1-3j*inv+3*inv**2)
    blocks=aa[:,:,None,None]*np.eye(3)+bb[:,:,None,None]*outer
    if self_term:
        diagonal=np.arange(len(src))
        blocks[diagonal,diagonal]=1j*K/(6*np.pi)*np.eye(3)
    return blocks.transpose(0,2,1,3).reshape(3*len(obs),3*len(src))


def water(singular,power):
    values=np.sort(np.asarray(singular,float))[::-1]
    values=values[values>0]
    if not len(values) or power==0:
        return 0.
    noise=1/values**2
    levels=(np.cumsum(noise)+power)/np.arange(1,len(noise)+1)
    active=np.flatnonzero(levels>noise)
    if len(active)==0:
        return 0.
    index=active[-1]
    allocated=np.maximum(levels[index]-noise,0)
    return float(np.log1p(allocated*values**2).sum())


def indices(values):
    if type(values) is not list or len(values)!=PORTS:
        raise ValueError('site count')
    if any(type(x) is not int or not 0<=x<SITES for x in values):
        raise ValueError('site index')
    if len(set(values))!=PORTS:
        raise ValueError('repeated site')
    return np.asarray(values,int)


def network(values):
    if type(values) is not list or len(values)!=DIM or any(type(row) is not list or len(row)!=DIM for row in values):
        raise ValueError('matrix size')
    if any(type(x) not in (float,int) or not -LIMIT<=x<=LIMIT for row in values for x in row):
        raise ValueError('nonfinite or out-of-range entry')
    matrix=np.asarray(values,float)
    if not np.array_equal(matrix,matrix.T) or np.linalg.norm(matrix,2)>LIMIT+1e-12:
        raise ValueError('reciprocity or reactive bound')
    return matrix


def channels(proposal):
    if type(proposal) is not dict or set(proposal)!={'a','b','c','r'}:
        raise ValueError('expected exactly a, b, c, r')
    src=sites(-2.25)[indices(proposal['a'])]
    obs=sites(2.25)[indices(proposal['b'])]
    relay=sites(0.)[indices(proposal['c'])]
    react=network(proposal['r'])
    internal=green(relay,relay,True)
    loss=LOSS*np.eye(DIM)+internal.imag
    if np.linalg.eigvalsh(loss)[0]<LOSS-1e-10:
        raise ValueError('radiation defect')
    response=np.linalg.solve(react-1j*LOSS*np.eye(DIM)-internal,green(relay,src))
    direct=green(obs,src)
    return direct,green(obs,relay)@response


def metrics(proposal):
    direct,scattered=channels(proposal)
    value=water(np.linalg.svd(direct+scattered,compute_uv=False),POWER)
    vacuum=water(np.linalg.svd(direct,compute_uv=False),POWER)
    if not (np.isfinite(value) and np.isfinite(vacuum)):
        raise ValueError('invalid capacity')
    return dict(score=value,vacuum=vacuum,difference=value-vacuum)


def evaluate(proposal):
    try:
        return metrics(proposal)['score']
    except (ValueError,TypeError,OverflowError,np.linalg.LinAlgError):
        return -1.


def seed():
    return dict(a=list(range(8)),b=list(range(40,48)),c=[0,1,2,3,44,45,46,47],
                r=np.zeros((DIM,DIM)).tolist())


def tests():
    base=seed()
    assert evaluate(base)>0
    for key,value in [('a',[0]*8),('b',list(range(41,49))),('c',[True]+list(range(1,8))),
                     ('r',(np.eye(DIM)*.8).tolist()),('r',np.ones((DIM,DIM)).tolist())]:
        assert evaluate({**base,key:value})==-1
    for bad in (np.nan,np.inf,1e-4):
        item=seed()
        item['r'][0][1]=bad
        assert evaluate(item)==-1
    assert np.isclose(water([2,2],3),2*np.log(7))
    assert np.isclose(water([1,.01],1),np.log(2))
    assert water([0,0],99)==0
    src,obs=sites(-2.25),sites(2.25)
    assert np.allclose(green(src,obs),green(obs,src).T)
    direct,scattered=channels(base)
    swapped,routed=channels({**base,'a':base['a'][::-1]})
    assert np.isclose(evaluate({**base,'a':base['a'][::-1]}),evaluate(base))
    assert np.allclose((swapped+routed).reshape(DIM,PORTS,3)[:,::-1],(direct+scattered).reshape(DIM,PORTS,3))
    assert np.allclose(green(sites(0),sites(0),True).imag.diagonal(),K/(6*np.pi))
    assert np.linalg.eigvalsh(green(sites(0),sites(0),True).imag)[0]>=-1e-10
    return metrics(base)


def main():
    if sys.argv[1:]==['--test']:
        print(json.dumps(tests()))
    elif sys.argv[1:]==['--seed']:
        print(json.dumps(seed()))
    else:
        print(json.dumps(metrics(json.load(sys.stdin))))


if __name__=='__main__':
    main()
