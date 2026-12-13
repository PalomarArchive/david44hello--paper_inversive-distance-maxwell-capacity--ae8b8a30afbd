#!/usr/bin/env python3
"""Spatial capacity numerical supplement, sweep."""
# version 1.00 - Orthogonal angular sectors, Cartesian dipole reference, matched grid and relay checks.
import json, os, time, traceback
from pathlib import Path
import numpy as np
import maxwell as mw


def save(output,report):
    tmp=output/'tmp.json'
    tmp.write_text(json.dumps(report,allow_nan=False))
    tmp.replace(output/'sweep.json')


def gpu_svd(array):
    import torch
    matrix=torch.as_tensor(array,dtype=torch.complex128,device='cuda')
    return torch.linalg.svdvals(matrix,driver='gesvd').cpu().numpy()


def port_sweep(output,report):
    configs=[('sphere',(1.,1.),(1.,1.),gap) for gap in (.25,.5,1.2)]
    configs+=[('unequal',(1.,1.),(.7,.7),.6)]
    for label,left,right,gap in configs:
        for kk in (.05,1.,3.,10.,np.pi):
            for mesh in [(40,0,128,36),(64,0,192,52)]:
                for tan in (False,True):
                    if tan and label!='sphere':
                        continue
                    evaluate(output,report,label,left,right,gap,kk,mesh,tan)


def volume_sweep(output,report):
    for kk in (.05,1.,3.,10.):
        for label,left,right,gaps in [('ball',(1.,1.),(1.,1.),[.25,.5,1.2]),
                                      ('spheroid',(.85,1.),(1.15,1.),[.25,.5])]:
            for gap in gaps:
                for mesh in [(18,3,96,20),(26,5,128,30)]:
                    evaluate(output,report,label,left,right,gap,kk,mesh,False)


def evaluate(output,report,label,left,right,gap,kk,mesh,tan):
    dist=left[1]+right[1]+gap
    blocks=mw.axial_blocks(left,right,dist,kk,mesh,tan)
    values=mw.angular_spectrum(blocks,gpu_svd)
    record=dict(case=label,left=left,right=right,gap=gap,k=kk,mesh=mesh,tan=tan,**mw.describe(values))
    if left[0]==left[1] and right[0]==right[1]:
        record['h']=float(np.arccosh((dist**2-left[0]**2-right[0]**2)/(2*left[0]*right[0])))
    index=len(report['vacuum'])
    np.save(output/f's{index:03d}.npy',values[values>1e-15])
    report['vacuum'].append(record)
    if index%5==0:
        print('vacuum',index,round(time.time()-report['start'],1),flush=True)
        save(output,report)


def relay_sweep(output,report):
    import torch
    for kk in (1.,3.):
        for gap in (.125,.25,.5):
            for res in (4,6,8):
                direct,inbound,outbound,self_field,mirror=mw.relay_matrices(res,gap,kk)
                to_gpu=lambda arr:torch.as_tensor(arr,dtype=torch.complex128,device='cuda')
                xx,yy,ss,dd=map(to_gpu,(inbound,outbound,self_field,direct))
                min_rad=torch.linalg.eigvalsh(ss.imag.contiguous())[0].item()
                assert min_rad > -1e-9
                row=dict(k=kk,gap=gap,grid=res,dimension=len(dd),min_radiation=min_rad,
                         vacuum=mw.describe(gpu_svd(direct)),responses={})
                for name,op in mw.responses(kk,mirror):
                    system=to_gpu(op)-ss
                    solved=torch.linalg.solve(system,xx)
                    residual=(torch.linalg.norm(system@solved-xx)/torch.linalg.norm(xx)).item()
                    assert residual<1e-9
                    scattered=yy@solved
                    total=dd+scattered
                    row['responses'][name]=dict(residual=residual,full=mw.describe(gpu_svd(total)),
                                                scattered=mw.describe(gpu_svd(scattered)))
                report['relay'].append(row)
                print('relay',kk,gap,res,round(time.time()-report['start'],1),flush=True)
                save(output,report)


def main():
    output=Path(os.environ['OUTPUT_DIR'])
    output.mkdir()
    report=dict(ok=False,start=time.time(),vacuum=[],relay=[],powers=list(mw.POWERS),levels=mw.LEVELS.tolist())
    try:
        import torch
        report.update(device=torch.cuda.get_device_name(),torch=str(torch.__version__),numpy=np.__version__)
        mw.test()
        fixture=mw.axial_blocks((1.,1.),(1.,1.),2.5,1.,(20,0,64,18))
        test_error=float(abs(gpu_svd(fixture)-mw.reference(fixture)).max())
        assert test_error<1e-12
        report['cpu_gpu_error']=test_error
        save(output,report)
        port_sweep(output,report)
        relay_sweep(output,report)
        volume_sweep(output,report)
        assert len(report['vacuum'])==110 and len(report['relay'])==18
        report['ok']=True
    except Exception:
        report['exception']=traceback.format_exc()
        print(report['exception'],flush=True)
    report['end']=time.time()
    save(output,report)
    print('SUCCESS',report['ok'],report['end']-report['start'],flush=True)


if __name__=='__main__':
    main()
