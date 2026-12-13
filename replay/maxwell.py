#!/usr/bin/env python3
"""Spatial capacity numerical supplement, maxwell."""
# version 1.00 - Axial Fourier decomposition with physical L2 weights, and independent Cartesian relay collocation.
import argparse
from pathlib import Path
import numpy as np

POWERS=(1.,1e2,1e4,1e8,1e12,1e18,1e24,1e32,1e40,1e48)
LEVELS=np.arange(8.,27.,2.)


def waterfill(singular,power):
    values=np.sort(np.asarray(singular,dtype=float))[::-1]
    assert np.isfinite(values).all() and np.all(values>=0) and power>0
    # Channels 1e-35 below unit amplitude are irrelevant to this fixed power grid.
    values=values[values>1e-35]
    if values.size==0:
        return [0.,0]
    floors=1/values**2
    trial=(power+floors.cumsum())/np.arange(1,len(values)+1)
    # Stop at the first inactive mode, before the floors can dwarf the budget.
    stop=np.flatnonzero(trial<=floors)
    count=int(stop[0]) if stop.size else len(values)
    if not count:
        return [0.,0]
    budget=trial[count-1]-floors[:count]
    assert abs(budget.sum()-power)<1e-7*power and budget.min()>=0
    return [float(np.log1p(budget*values[:count]**2).sum()),count]


def describe(singular):
    singular=np.sort(singular)[::-1]
    return dict(top=float(singular[0]),counts=[int((singular>np.exp(-tt)).sum()) for tt in LEVELS],
                capacity=[waterfill(singular,pp) for pp in POWERS])


def grid(shape,nlat,nrad):
    width,height=shape
    u,w=np.polynomial.legendre.leggauss(nlat)
    if nrad:
        rr,wr=np.polynomial.legendre.leggauss(nrad)
        rr,wr=(rr+1)/2,wr/2
        factor=width**2*height*wr*rr**2
        area=2*np.pi*np.outer(factor,w).ravel()
        u=np.tile(u,nrad)
        radial=np.repeat(rr,nlat)
    else:
        radial=np.ones(nlat)
        area=2*np.pi*w*width*np.hypot(height*np.sqrt(1-u**2),width*u)
    return radial*width*np.sqrt(1-u**2),radial*height*u,area,u


def angular_field(source,receiver,dist,k,nphi,tangent):
    # Rows use the source frame at azimuth zero. Columns use the rotating receiver frame.
    ca,za,wa,ua=source
    cb,zb,wb,ub=receiver
    ra=ca[:,None,None]
    rb=cb[None,:,None]
    dz=dist-za[:,None,None]-zb[None,:,None]
    phi=2*np.pi*np.arange(nphi)/nphi
    co,si=np.cos(phi),np.sin(phi)
    rad=np.sqrt(ra*ra+rb*rb-2*ra*rb*co+dz*dz)
    scalar=np.exp(1j*k*rad)/(4*np.pi*rad)*np.sqrt(np.outer(wa,wb))[:,:,None]
    inv=1/(k*rad)
    iso=scalar*(1+1j*inv-inv**2)
    axis=scalar*(-1-3j*inv+3*inv**2)/rad**2
    source_vec=(rb*co-ra,rb*si,dz)
    receiver_vec=(rb-ra*co,ra*si,dz)
    rotation=((co,-si,0),(si,co,0),(0,0,1))
    # For spheres Z points to the other center in the definition of both colatitudes.
    if tangent:
        sa=np.sqrt(1-ua**2)[:,None,None]
        sb=np.sqrt(1-ub**2)[None,:,None]
        ua=ua[:,None,None]
        ub=ub[None,:,None]
        rotation=((ua*ub*co-sa*sb,-ua*si),(ub*si,co))
        source_vec=(source_vec[0]*ua-sa*dz,source_vec[1])
        receiver_vec=(receiver_vec[0]*ub+sb*dz,receiver_vec[1])
    for aa,row in enumerate(rotation):
        for bb,entry in enumerate(row):
            yield aa,bb,iso*entry+axis*source_vec[aa]*receiver_vec[bb]


def axial_blocks(left,right,distance,k,grid_spec,tangent=False):
    nlat,nrad,nphi,mmax=grid_spec
    assert distance>left[1]+right[1] and 2*mmax<nphi
    assert not tangent or (not nrad and left[0]==left[1] and right[0]==right[1])
    first,second=grid(left,nlat,nrad),grid(right,nlat,nrad)
    stride=2 if tangent else 3
    size=len(first[0])*stride
    stack=np.empty((mmax+1,size,size),dtype=complex)
    for aa,bb,field in angular_field(first,second,distance,k,nphi,tangent):
        ft=np.fft.fft(field,axis=-1)[:,:,:mmax+1]/nphi
        stack[:,aa::stride,bb::stride]=np.moveaxis(ft,-1,0)
    return stack


def angular_spectrum(blocks,svd):
    bands=svd(blocks)
    return np.sort(np.concatenate([bands.ravel(),bands[1:].ravel()]))[::-1]


def green(obs,src,k,same=False):
    delta=obs[:,None,:]-src[None,:,:]
    radius=np.linalg.norm(delta,axis=-1)
    if same:
        np.fill_diagonal(radius,1.)
    assert radius.min()>0
    unit=delta/radius[:,:,None]
    dyad=unit[:,:,:,None]*unit[:,:,None,:]
    inv=1/(radius*k)
    scalar=np.exp(1j*k*radius)/(4*np.pi*radius)
    blocks=(scalar*(1+1j*inv-inv**2))[:,:,None,None]*np.eye(3)
    blocks+=(scalar*(-1-3j*inv+3*inv**2))[:,:,None,None]*dyad
    if same:
        blocks[np.arange(len(obs)),np.arange(len(obs))]=1j*k/(6*np.pi)*np.eye(3)
    return blocks.transpose(0,2,1,3).reshape(len(obs)*3,len(src)*3)


def lattice(resolution):
    points=(np.arange(resolution)+.5)*2/resolution-1
    all_xyz=np.array(np.meshgrid(points,points,points,indexing='ij')).reshape(3,-1).T
    keep=all_xyz[np.linalg.norm(all_xyz,axis=1)<1]
    return keep,(2/resolution)**3


def relay_matrices(resolution,gap,k):
    mid,vol=lattice(resolution)
    shift=np.array([0.,0.,2.+gap])
    src,obs=mid-shift,mid+shift
    direct=green(obs,src,k)*vol
    inbound=green(mid,src,k)*vol
    outbound=green(obs,mid,k)*vol
    eye=np.eye(len(mid)*3)
    self_field=green(mid,mid,k,True)*vol-eye/(3*k*k)
    # Mirror the z coordinate of the sample, keeping the component basis fixed.
    lookup={tuple(np.round(point,10)):ii for ii,point in enumerate(mid)}
    index=[lookup[tuple(np.round(point*[1,1,-1],10))] for point in mid]
    permutation=np.kron(np.eye(len(mid))[index],np.eye(3))
    assert np.array_equal(permutation,permutation.T)
    return direct,inbound,outbound,self_field,permutation


def responses(k,mirror):
    # L maps induced source to total field. Im L is negative definite.
    eye=np.eye(len(mirror))
    for name,eps in [('dielectric',12+.1j),('plasmonic',-2+.2j)]:
        yield name,eye/(k*k*(eps-1))
    for coupling in [0.,.05,.2,.5]:
        yield 'swap_'+str(coupling),(.02-.04j)*eye+coupling*mirror


def reference(values):
    return np.linalg.svd(values,compute_uv=False)


def test():
    assert np.isclose(waterfill([1,1],4)[0],2*np.log(3))
    assert waterfill([.001,1],1)[1]==1
    assert np.isclose(grid((1,1),5,0)[2].sum(),4*np.pi)
    assert np.isclose(grid((1,1),5,3)[2].sum(),4*np.pi/3)
    # Direct Cartesian matrix on both complete azimuth grids, no rotation matrices or FFT.
    angles=2*np.pi*np.arange(15)/15
    for left,right,nrad in [((1.,1.),(.7,.7),0),((.8,1.),(1.,.9),2)]:
        def explicit(shape,sign):
            rho,zz,area,_=grid(shape,3,nrad)
            xyz=np.array([[rr*np.cos(phi),rr*np.sin(phi),sign*(depth-1.4)]
                          for rr,depth in zip(rho,zz) for phi in angles])
            return xyz,np.repeat(np.sqrt(area/15),45)
        aa,wa=explicit(left,1)
        bb,wb=explicit(right,-1)
        direct=reference(green(aa,bb,2.)*wa[:,None]*wb[None,:])
        blocks=axial_blocks(left,right,2.8,2.,(3,nrad,15,7))
        assert np.allclose(angular_spectrum(blocks,reference),direct,rtol=1e-9,atol=1e-13)
    direct,inbound,outbound,self_field,mirror=relay_matrices(4,.25,1.)
    assert np.max(abs(self_field-self_field.T))<1e-13
    assert np.linalg.eigvalsh(self_field.imag).min()>-1e-12
    for name,op in responses(1.,mirror):
        assert np.allclose(op,op.T) and np.linalg.eigvalsh(-op.imag).min()>0
        full=direct+outbound@np.linalg.solve(op-self_field,inbound)
        reverse=direct.T+inbound.T@np.linalg.solve(op-self_field,outbound.T)
        assert np.allclose(reverse,full.T)
    print('PASS Cartesian vs Fourier, L2 weight, reciprocity, dissipation and water filling')


if __name__=='__main__':
    if __import__('sys').argv[1:]==['--test']:
        test()
    else:
        raise SystemExit('Use --test or import the operators')
