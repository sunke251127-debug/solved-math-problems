"""Regenerate the five depth-dependent cone inequalities and gauge calibration."""
import argparse
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.append(str(HERE.parent/'code'))
from itertools import product
from comb import LOW,HIGH,ZERO
from five_arms import A,G,S,O,action,phi,vec,form
from lean_radial import file,OUTPUT
from lean_yard import press


def lines():
    base={(0,0),(0,-1)}
    def groups(g):
        X=action(S,g)
        T=[]
        for f in [LOW,HIGH]:
            u,r,c=g
            p,t,b=f
            h=phi(p,g), (r-t if c else r+t)%6,c!=b
            T.append((action(S,h),vec(h)))
        return [(X,vec(g))]+T
    def search(X,Y):
        for f in sorted(product(range(-6,7),repeat=2),key=lambda v:sum(map(abs,v))):
            lo=max(form(x,f) for B,_ in X for x in B)
            hi=min(form(x,f) for B,_ in Y for x in B)
            gap=max(abs(f[0]),abs(f[1]),abs(f[0]-f[1]))
            if lo+gap>=hi:continue
            u=form(X[0][1],f)
            w=form(Y[0][1],f)
            if u>0 or w<0:continue
            if (all(form(v,f)+u<=0 for _,v in X[1:]) and
                all(form(v,f)+w>=0 for _,v in Y[1:])):
                return f,lo,hi,gap
        raise AssertionError('cone separation failed')
    for i,g in enumerate(G):
        yield -1,i,search([(A-action(base,g),O)],groups(g))
        for j in range(i+1,len(G)):
            yield i,j,search(groups(g),groups(G[j]))


def screens():
    proof=['']*3
    for k,(i,j,(f,a,b,r)) in enumerate(lines()):
        if i<0:
            statement=f'wall{j} : Backstop (base.toFinset \\ (outlet g{j}).area) g{j}'
        else:
            statement=f'sep{i}_{j} : Between g{i} g{j}'
        proof[k%3]+=f'''
theorem {statement} := by
  refine ⟨{f},{a},{b},{r},?_⟩
  unfold SectorWall Tilt
  decide +kernel
'''
    for i,t in enumerate(proof):
        file('CombWall'+str(i),'RookFiveMarks CombFence',
             'namespace RookFive\n'+t+'\nend RookFive',32000000)


def calibrate():
    press('Five',(1,1,1,1,1))
    s=OUTPUT.pop('BoughFivePress')
    OUTPUT['CombPress']=s.replace('Forests.Five','Forests.Bristle')
    del OUTPUT['BoughFiveRealize']


def main(write=False):
    screens()
    calibrate()
    base = HERE.parent/'formal' if HERE.name == 'code' else HERE/'formal'
    for name, text in OUTPUT.items():
        text = text.replace('by code/lean_radial.py', 'by radial/lean_comb.py')
        text = text.replace('by radial/lean_radial.py', 'by radial/lean_comb.py')
        text = text.replace('private theorem traceRows_complete', 'theorem traceRows_complete')
        p = base/(name+'.lean')
        if write and (not p.is_file() or p.read_text('utf8') != text):
            p.write_text(text, encoding='utf8', newline='\n')
        assert p.read_text('utf8') == text, name
    print('Checked', len(OUTPUT), 'modules for depth-dependent combs.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    main(parser.parse_args().write)
