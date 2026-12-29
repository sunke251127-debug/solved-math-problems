"""Local lower bounds for each usable branch of a frame at order nine."""
import argparse
from functools import cache
from collections import defaultdict
from nine_frames import FORMS, options, stock
from lean_nine_ends import put, start
from lean_six_tips import mod, old, need
from lean_assembly import arm as flat_proof
from lean_wide_caps import arm as deep_proof, needed as wide_ids


@cache
def used():
    d=defaultdict(set)
    for tag,(_,a,b,*_) in FORMS.items():
        for j,u,v,L,R in options(tag):
            if L and R:
                d[a].update(L)
                d[b].update(R)
    return d


@cache
def extra(x):
    seen=set(wide_ids()) if x=='W' else set()
    return sorted(used()[x]-seen)


@cache
def arm_ref(x,i):
    if x in ('P8','6'):
        k=8 if x=='P8' else 6
        assert i in set(old(k)+need(k))
        return mod(k,i), f'Arm{k}x{i}.ready'
    if x=='W' and i in wide_ids():
        return f'Ray11x{i}', f'ReachWx{i}.limb'
    chunk=2 if x=='P10' else 4
    suffix='ready' if x=='P10' else 'limb'
    return f'NineArm{x}g{extra(x).index(i)//chunk}', f'NineCap{x}x{i}.{suffix}'


def generate(x,write):
    ref={}
    for i in extra(x):
        name,_=arm_ref(x,i)
        if x=='P10':
            head=start('LimbCert','TailsP10')
            t=flat_proof(10,i,stock(x)[i])
            t=t.replace(f'Arm10x{i}',f'NineCap{x}x{i}').replace('addP8row','addP10row')
        else:
            head=start('LongRows','Tails'+x)
            t=deep_proof(3 if x=='W' else 1,i,stock(x)[i])
            t=t.replace(f'ReachWx{i}',f'NineCap{x}x{i}').replace('addWrow',f'add{x}row')
        ref.setdefault(name,head).append(t)
    for name,out in ref.items():
        put(name,out,write,core=False,script='lean_nine_arms')
    print(x,len(extra(x)),'bounds in',len(ref),'modules',flush=True)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    a=ap.parse_args()
    for x in ('V','5','W','P10'):
        generate(x,a.write)
