"""Long-length certificate: uniform log-Cassini bound and a finite odd-r strip."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from math import isqrt,factorial
from critical import critical
from window_upper import table
import os,sys,tempfile,subprocess

def exp_upper(x):
    return sum(x**i/factorial(i) for i in range(12))+x**12/factorial(12)/(1-x/13)
def constants():
    c=F(54,100);v=F(1,8)
    A=exp_upper(c)
    assert A<F(50,29)
    assert (A+1/A)/12+v*v*A<F(2,9)
    assert c*F(15,8)>1
    assert F(1,9)/(1-F(1,18)/F(15,8)**2)<F(1,8)
    assert F(1,8) < F(36,1000) * F(15,8)**2
    assert F(1,8)/F(15,8)<F(67,1000)
    assert F(964,1000)*(F(1,2)-c/3+c*c/8-c**3/30)>F(335,1000)
    assert 1/(1-F(11,48))<F(13,10)
    assert exp_upper(F(44,800))<1+F(46,800)
    assert v*(1+v)*A<F(1,4)
    # even residual at r=2, successive multiplier < .27
    assert v*(1+v)*A*F(1,4)*exp_upper(F(88,800))<F(1,8)
    assert F(1,4)*exp_upper(F(44,800))<F(27,100)
    assert F(27,100)*3*5<2*4
    # s0 >= 1/70 for w <= 1100, as sinh(1/70) < 1/(2 sqrt(1100))
    assert (exp_upper(F(1,70))-1)**2*4400<1

def cap(p):
    if p<=34:
        _,(l,q)=critical(p)
        assert l>0
        return -(-q//(p*p))
    if p<=60:return -(-1169529//(p*p))
    return 600
def need(p):
    b=cap(p)
    z=[i for i in [0,1,3,6,12,24,40,60,100,160,240,360,500,750] if i<b]+[b]
    bad=set()
    for a,c in zip(z,z[1:]):
        h=F(isqrt((1+4*a)*10**12)-10**6,2*10**6)
        y=h*F(58,100)
        delta=F(268,1000)+F(629,1000)*y/(1+y)
        w=c*(1+F(46,100*p))
        assert 0<w<1100
        # D(m) = sinh(2 m sigma) / sinh(2 sigma), v=1/(2w).
        # D(m+1)=(2+1/w) D(m)-D(m-1).
        d,e=w.denominator,w.numerator
        u,v=0,1
        den=1
        for m in range(1,129):
            if not m%2:
                if 13*m*m*den*delta.denominator>=10*p*v*delta.numerator:
                    bad.add(m-1)
            u,v=v,(2*e+d)*v-e*e*u
            den*=e
    assert 127 not in bad
    return sorted(bad)

def worklist():
    constants()
    for P,p,k,n,z in table():
        if P<=60:assert z+1<1169529*10**5
        else:assert z+1<600*P*P*10**5
    tasks=[]
    for p in range(8,45):
        a=need(p)
        print('remainder',p,cap(p),len(a),min(a,default=0),max(a,default=0),flush=True)
        if p==44:assert not a
        tasks.extend((p,r,p*(r+1)+r+2,cap(p)) for r in a)
    return tasks
def main(jobs):
    tasks=worklist()
    src=Path(__file__).resolve().with_name('window_tail.cpp')
    with tempfile.TemporaryDirectory() as d:
        exe=Path(d)/('tail.exe' if os.name=='nt' else 'tail')
        subprocess.run(['g++','-std=c++17','-O3','-ffp-contract=off','-fno-fast-math',
                        str(src),'-o',str(exe)],check=True)
        def run(team):
            data='\n'.join(' '.join(map(str,row)) for row in team)+'\n'
            r=subprocess.run([str(exe)],input=data,capture_output=True,text=True)
            if r.returncode:print(r.stdout,r.stderr,flush=True)
            r.check_returncode()
            a=r.stdout.strip().split()
            assert len(a)==8 and a[0]=='total' and int(a[1])==4*len(team) and a[2:4]==['bad','0']
            print('verified group',r.stdout.strip(),flush=True)
            return int(a[5])
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            counts=list(pool.map(run,[tasks[i::jobs] for i in range(jobs)]))
        print('PASS long tail',len(tasks),'pairs',sum(counts),'prefix comparisons')
if __name__=='__main__':
    if not __debug__:raise SystemExit('use assertions')
    main(int(sys.argv[1]) if len(sys.argv)>1 else 3)
