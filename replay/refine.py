#!/usr/bin/env python3
"""Spatial capacity numerical supplement, refine."""
# version 1.00 - Graded meridians, greater radial order, streamed FFT, extra voxel resolutions.
import os, time, json, traceback
from pathlib import Path
import numpy as np
import maxwell as mw
from sweep import save, gpu_svd


def graded(shape,na,nr):
    # u=1-2x² and radial fraction=1-y² concentrate samples on facing caps.
    xx,wx=np.polynomial.legendre.leggauss(na)
    yy,wy=np.polynomial.legendre.leggauss(nr)
    xx=(xx+1)/2
    yy=(yy+1)/2
    uu=1-2*xx**2
    rr=1-yy**2
    width,height=shape
    weights=2*np.pi*width**2*height*np.outer(wy*yy*rr**2,wx*2*xx).ravel()
    assert np.isclose(weights.sum(),4*np.pi*width**2*height/3)
    angles=np.tile(uu,nr)
    radial=np.repeat(rr,na)
    return radial*width*np.sqrt(1-angles**2),radial*height*angles,weights,angles


def solve_blocks(source,receiver,gap,kk,phi,orders):
    import torch
    length=len(source[0])
    blocks=torch.empty((orders+1,3*length,3*length),device='cuda',dtype=torch.complex128)
    for start in range(0,length,32):
        limited=tuple(x[start:start+32] for x in source)
        end=min(length,start+32)
        for aa,bb,array in mw.angular_field(limited,receiver,2+gap,kk,phi,False):
            tensor=torch.as_tensor(array,device='cuda')
            projected=torch.fft.fft(tensor,dim=-1,norm='forward')[:,:,:orders+1]
            blocks[:,3*start+aa:3*end:3,bb::3]=projected.permute(2,0,1)
    return mw.angular_spectrum(blocks,gpu_svd)


def volumes(output,report):
    for case,shapes in [('ball',((1.,1.),(1.,1.))),('spheroid',((.85,1.),(1.15,1.)))]:
        for gap in (.25,.5):
            for mesh in [(27,7,128,28),(35,9,160,36),(41,10,192,40)]:
                na,nr,phi,orders=mesh
                left,right=[graded(shape,na,nr) for shape in shapes]
                values=solve_blocks(left,right,gap,3.,phi,orders)
                np.save(output/f'v{len(report["vacuum"]):02d}.npy',values[values>1e-15])
                record=dict(case=case,gap=gap,k=3.,mesh=mesh,**mw.describe(values))
                report['vacuum'].append(record)
                print(case,gap,mesh,record['capacity'][3][0],round(time.time()-report['start'],1),flush=True)
                save(output,report)


def extra_relay(res):
    import torch
    direct,xx,yy,ss,mirror=mw.relay_matrices(res,.25,3.)
    vacuum=mw.describe(gpu_svd(direct))
    matrices=[torch.as_tensor(mat,device='cuda') for mat in [direct,xx,yy,ss]]
    dd,xx,yy,ss=matrices
    radiation=torch.linalg.eigvalsh(ss.imag.contiguous())[0].item()
    assert radiation>-1e-9
    responses={}
    for name,op in mw.responses(3.,mirror):
        if name not in ('dielectric','plasmonic','swap_0.2'):
            continue
        system=torch.as_tensor(op,device='cuda')-ss
        solution=torch.linalg.solve(system,xx)
        residual=(torch.linalg.norm(system@solution-xx)/torch.linalg.norm(xx)).item()
        assert residual<1e-9
        responses[name]=dict(residual=residual,full=mw.describe(gpu_svd(dd+yy@solution)))
    return dict(grid=res,dimension=len(dd),k=3.,gap=.25,vacuum=vacuum,min_rad=radiation,responses=responses)


def main():
    output=Path(os.environ['OUTPUT_DIR'])
    output.mkdir()
    report=dict(ok=False,start=time.time(),powers=list(mw.POWERS),vacuum=[],relay=[])
    try:
        import torch
        report['device']=torch.cuda.get_device_name()
        # Compare the streamed routine with the original FFT on one ungraded grid.
        mesh=(14,2,64,12)
        ref=mw.axial_blocks((1.,1.),(1.,1.),2.25,3.,mesh)
        baseline=mw.angular_spectrum(ref,mw.reference)
        test=mw.grid((1.,1.),14,2)
        error=float(np.max(abs(solve_blocks(test,test,.25,3.,64,12)-baseline)))
        assert error<1e-12
        report['stream_test_error']=error
        volumes(output,report)
        for size in [10,12]:
            report['relay'].append(extra_relay(size))
            save(output,report)
        report['ok']=True
    except Exception:
        report['exception']=traceback.format_exc()
        print(report['exception'],flush=True)
    report['end']=time.time()
    save(output,report)
    print('SUCCESS',report['ok'],report['end']-report['start'],flush=True)


if __name__=='__main__':
    main()
