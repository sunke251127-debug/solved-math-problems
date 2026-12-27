"""Build the even leaf lists and their uniform interface certificates for k=6."""
from functools import cache
import argparse
from splice import pieces,port,transform,O
from lean_join import (bodies,turn,extend_rooms,Posts,Hub,front,emit_tails,
                       records,bump,SAVED,FOLDER,end_file)
from lean_catalogue8 import sets, header
from lean_assembly import arm, usable_ids


@cache
def all_bodies(k):
    if k in (2,5,6):
        return bodies(k)
    assert k in (4,7)
    reps=set()
    for x in pieces(k):
        for j in x.ends:
            p,d=x.sign[j].p,x.sign[j].i
            t=x.value(j)
            if not all(r>=k//2-int(k%2==0 and u==d%2) for u,m,r in t):
                continue
            for f in (False,True):
                reps.add(tuple(sorted(transform(x.S-port(p,d),p,d,O,0,f))))
    out=list(map(list,sorted(reps)))
    assert len(out)=={4:12,7:176}[k]
    return out


@cache
def all_tails(k):
    if k in (6,8):
        return sets()[k]
    return extend_rooms(all_bodies(k))[0]


def tailmod(k):
    return 'TailsP8' if k==8 else 'Tails'+str(k)


def addmod(k):
    return 'addP8' if k==8 else 'add'+str(k)


@cache
def leaders(k):
    assert k in (5,7)
    B=all_bodies(k)
    part=[i for i,x in enumerate(B) if sorted(x)<sorted((b,a) for a,b in x)]
    assert 2*len(part)==len(B)
    return part


@cache
def old(k):
    if k not in (6,8):
        return []
    return sorted({i for b in ('BC' if k==6 else 'A')
                   for i in usable_ids(Hub,Posts[b],all_tails(k))})


@cache
def need(k):
    u=all_tails(k)
    if k==2:
        return list(range(len(u)))
    if k==4:
        return usable_ids(Hub,Posts['A'],u)
    if k==6:
        return sorted(set(range(len(u)))-set(old(k))-{6,36})+[6,36]
    assert k==8
    B=all_bodies(5)
    return sorted({j for i in leaders(5) for j,x in enumerate(u) if not bump(B[i],x)}-set(old(k)))


def mod(k,i):
    if i in old(k):
        return f'Arms{k}G{old(k).index(i)//(4 if k==8 else 6)}'
    return f'Tips{k}G{need(k).index(i)//(4 if k==8 else 6)}'


def save(args,script):
    for name,s in SAVED.items():
        for f in ['lean_join.py','lean_assembly.py','lean_five.py']:
            s=s.replace(f,script)
        path=FOLDER/(name+'.lean')
        if args.write:
            path.write_text(s,encoding='utf-8',newline='\n')
        if path.read_text(encoding='utf-8')!=s:
            raise ValueError(name)
    print('Verified',len(SAVED),'files')


def proof():
    for k in (4,7):
        b=all_bodies(k)
        out=header('LeafReal','LeafScreen')+records('branch'+str(k),b)
        end_file('Leaves'+str(k),out)
    emit_tails(4,*extend_rooms(all_bodies(4)),'TailCheck\nimport Leaves4')
    for k in (2,4,6,8):
        print(k,len(need(k)),'additional wings')
        data={}
        for i in need(k):
            name=mod(k,i)
            if name not in data:
                data[name]=header('LimbCert',tailmod(k))
            text=arm(k,i,all_tails(k)[i])
            if k in (2,4):
                text=text.replace('addP8row',addmod(k)+'row')
            data[name].append(text)
        for name,lines in data.items():
            end_file(name,lines)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    args=ap.parse_args()
    proof()
    save(args,'lean_six_tips.py')
