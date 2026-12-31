"""Clean-directory reproduction of the two induced-matching constructions.
Uses no third-party packages, optimizer, or network. Assertions must be active.
"""
from pathlib import Path
import hashlib, subprocess, sys, tempfile, shutil
from itertools import product
from collections import defaultdict

def scale():
    from ports import check, modular, tensor
    for d,m in [(1,2),(2,2),(2,3),(3,2),(2,4)]:
        G=list(product(range(2*m),repeat=d))
        pos={g:i for i,g in enumerate(G)}
        norm=defaultdict(list)
        for y in product(range(m),repeat=d):
            norm[sum(z*z for z in y)].append(y)
        A=max(norm.values(),key=len)
        assert (d*m*m+1)*len(A)>=m**d
        def shift(k,x,sign):
            return pos[tuple((a+sign*b)%(2*m) for a,b in zip(k,x))]
        M=check([[(shift(k,x,1),shift(k,x,-1)) for x in A] for k in G],len(G))
        h=2 if len(G)<=16 else 1
        t,words=tensor(M,h)
        assert len(t)==len(G)**h and len(t[0])==len(A)**h
        print('equal norm: d, m, b, a, h, n, q',d,m,len(G),len(A),h,len(t),len(t[0]))
    modular(4,[0,1])
    try:modular(4,[0,2])
    except AssertionError:pass
    else:raise RuntimeError('ambiguous modular midpoint accepted')
    for d in range(4,17):
        b=2**(d*d+d); n=b**d
        m=2**d; lo=2**(d*d-3*d)
        assert (d*m*m+1)*lo<=m**d
        q=lo**d
        C=d*(2*n)*(b-1)
        P=C+2*(n-1)+2*n-q
        limit=2**(d**3+3*d*d)
        assert 2*(n-1+P)+2<=limit and 4*P+2<=limit
        hi=2**((d+1)**3+3*(d+1)**2)-1
        assert hi**3 <= n*n*q*(1<<(28*d*d))
        assert hi**4 <= (n*q)**2*(1<<(40*d*d))
    print('Scaling inequalities verified with q at its proven lower value for 4 <= d <= 16.')

def main():
    if not __debug__:raise RuntimeError('Do not use -O')
    if len(sys.argv)>1:
        assert sys.argv[1:]==['scale']
        scale()
        return
    D=Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(prefix='port-audit-') as d:
        W=Path(d)
        for f in ['ports.py','ports_check.py','ports_unit.py','port_lanes.py',Path(__file__).name]:
            shutil.copyfile(D/f,W/f)
            print(hashlib.sha256((W/f).read_bytes()).hexdigest(),f)
        for cmd in [[Path(__file__).name,'scale'],['ports_check.py'],['ports_unit.py'],['port_lanes.py']]:
            print('Running',*cmd,flush=True)
            out=subprocess.check_output([sys.executable,'-B','-S','-X','utf8',*cmd],cwd=W,encoding='utf8')
            print(out.rstrip(),flush=True)
            if cmd[0]=='ports_check.py':
                assert 'Marked labels 3540 counterfactuals verified 3540' in out
                runs=[t.rsplit(': ',1)[1].split() for t in out.splitlines() if 'dp-states' in t]
                assert len(runs)==16 and sum(s[7]!='-' for s in runs)==10
            if cmd[0]=='port_lanes.py':
                runs=[t.rsplit(': ',1)[1].split() for t in out.splitlines() if 'dp, states' in t]
                assert len(runs)==5 and sum(s[5]!='-' for s in runs)==3 and sum(int(s[3]) for s in runs)==2664
            if cmd[0]=='ports_unit.py':
                runs=[t.rsplit(': ',1)[1].split() for t in out.splitlines() if 'dp, states' in t]
                assert len(runs)==10 and sum(s[6]!='-' for s in runs)==8 and sum(int(s[4]) for s in runs)==1738
        print('Clean-copy private-marker audit passed.')
if __name__=='__main__':main()
