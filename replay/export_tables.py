#!/usr/bin/env python3
"""Spatial capacity supplement. Rebuild tables from saved or regenerated sweep summaries."""
# version 1.00 - Export all powers, count unpaired cases as errors and keep refinements separate.
import argparse,csv,json
from pathlib import Path


def table(path,header,rows):
    with path.open('w',newline='') as stream:
        writer=csv.writer(stream)
        writer.writerow(header)
        writer.writerows(rows)


def vacuum(data):
    items=data['vacuum']
    for idx,high in enumerate(items):
        if high['mesh'][0] not in (26,64):
            continue
        low,=[item for item in items if item['mesh'][0]<high['mesh'][0] and
              all(item[key]==high[key] for key in ('case','left','right','gap','k','tan'))]
        for pp,small,large in zip(data['powers'],low['capacity'],high['capacity']):
            yield [idx,high['case'],high['tan'],high['k'],high['gap'],pp,small[0],large[0],
                   abs(small[0]-large[0])/large[0],large[1]]


def relays(data,refined):
    for row in data['relay']:
        for name,resp in row['responses'].items():
            for idx,pp in enumerate(data['powers']):
                direct=row['vacuum']['capacity'][idx][0]
                full=resp['full']['capacity'][idx][0]
                scatter=None if refined else resp['scattered']['capacity'][idx][0]
                yield [row['k'],row['gap'],row['grid'],pp,name,direct,full,scatter,full/direct]


def volume(data):
    for shape in ('ball','spheroid'):
        for gap in (.25,.5):
            cases=sorted([x for x in data['vacuum'] if x['case']==shape and x['gap']==gap],key=lambda x:x['mesh'])
            assert len(cases)==3
            for idx,pp in enumerate(data['powers']):
                first,second,third=[c['capacity'][idx][0] for c in cases]
                yield [shape,gap,3,pp,first,second,third,abs(second-third),abs(second-third)/third]


def main():
    parser=argparse.ArgumentParser()
    ref=Path(__file__).resolve().parent/'reference'
    parser.add_argument('--base',type=Path,default=ref/'sweep.json')
    parser.add_argument('--refined',type=Path,default=ref/'refined.json')
    parser.add_argument('--out',type=Path,required=True)
    args=parser.parse_args()
    base=json.loads(args.base.read_text())
    fine=json.loads(args.refined.read_text())
    assert base['ok'] and fine['ok']
    assert len(base['relay'])==18 and len(fine['relay'])==2 and len(base['vacuum'])==110
    args.out.mkdir(exist_ok=False)
    table(args.out/'convergence.csv',['fine_idx','type','tangent','k','gap','power','coarse_nats','fine_nats','relative_change','fine_active'],vacuum(base))
    header=['k','gap','grid','power','model','vacuum_nats','full_nats','scattered_nats','full_over_vacuum']
    table(args.out/'relay.csv',header,relays(base,False))
    table(args.out/'refined_relay.csv',header,relays(fine,True))
    table(args.out/'refined_volume.csv',['type','gap','k','power','graded27','graded35','graded41','absolute_change','relative_change'],volume(fine))


if __name__=='__main__':
    main()
