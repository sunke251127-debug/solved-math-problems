"""Independent bookkeeping for the finite window. No numerical search.
The positive arithmetic checks cover the identical task strings used in each row run.
"""
from check_window_high import lower,ends,core,upper as upper_charts,limit,limit_peak,ceil_weight
from check_window_bridge import charts
from check_window_direct import high,upper,cell_count,compile_binary,table,S
from check_window_peak import subfamilies,byP,count
from check_window_short import count as short_count
from critical import critical
from fractions import Fraction as F
from functools import cache
from collections import Counter
from itertools import chain
import tempfile,subprocess
R=lambda x:F(str(x))
@cache
def C(p):return F(ceil_weight(p),S)

def cover(rows,lo,hi):
    last=lo
    for x,y in sorted(rows):
        if y<=last:continue
        if x>last:break
        last=y
    assert last>=hi,(lo,last,hi,rows)

def tiled(rows,l,h,w,t):
    # Check every vertical strip, including its two edges.
    cuts=sorted({l,h}|{x for row in rows for x in row[:2] if l<x<h})
    assert cuts[0]==l and cuts[-1]==h and len(cuts)>=2
    for x,y in zip(cuts,cuts[1:]):
        cover([(u,v) for a,b,u,v in rows if a<=x and y<=b],w,t)

def critical_table():
    t=table()
    l=0
    for p in range(8,36):
        j,(a,b)=critical(p)
        assert l<a and j>p
        l=b
        if p<=34:
            assert b<=C(p)<b+F(1,S)
            if p<34:assert b*S<byP[56][-1]
            else:assert upper[56]<a<b<F(byP[35][-1],S)
        else:assert a>upper[35]
    assert C(8)<4330 and C(9)<101*9**2
    for P,p,k,n,z in t:
        assert p==max(55,P) and k%2==0 and 16*p*(k+1)<=100*(n-1)<=27*p*(k+1)
        if p<=250:
            assert (161 if p<=95 else 101)<=k<=limit_peak(p)
            assert (P,P) in subfamilies(p)
            assert F(z,S)>F(45,46)*upper[P]>F(94,100)*C(p)
        else:
            assert 96<=k<240
            assert F(z,S)>F(27,28)*upper[P]>F(9,10)*C(p)
        if P>35:
            a=byP[P-1]
            assert ((P<=56 and z+1<a[-1]) or (P>56 and z>a[-1]+1))
            assert k<=a[2] and (P<=73 or a[2]-k<=2)
    for p in range(8,2625):
        c=C(p)
        assert max(841,p*p)<c<1006*p*p
        if 35<=p<=43:assert c==1169529
        if p>=44:assert c<=605*p*p
        if p>=251:assert c<97*p*p
        if p>=35:
            assert c>=upper[35] and c>=upper[p]
            # Smaller P<=34 also dominated by the group covering P=35.
            if 47<=p<=250:
                for P in range(35,p+1):
                    assert any(P<=b and (P==a or upper[P]<F(byP[a][-1],S))
                               for b,a in subfamilies(p)),(p,P)
            if p>=251:assert upper[35]<F(byP[p][-1],S)
    print("PASS odd bounds, ordered contacts, caps, lengths, reference domination",len(t))

def high_cover():
    groups=list(chain(lower(),ends(),core(),upper_charts()))
    bridge=list(charts())
    assert (len(groups),len(bridge))==(86,32)
    assert len(set(groups))==86 and len(set(bridge))==32
    for src,b in [(groups,False),(bridge,True)]:
        independent=[g for g in src if g[7]==5]
        assert all((h,i,n,r)==((251,2622,96,0) if b else (8,8,1024,0))
                   for h,i,n,x,y,w,t,act,r in independent)
        tiled([(R(x),R(y),R(w),R(t)) for h,i,n,x,y,w,t,act,r in independent],
              F(35,100),10,F(48 if b else 15,1000),1)
    assert (8,2624,160,20,64,0,1,0,0) in groups
    assert (8,2624,160,64,64,0,2,4,0) in groups
    assert (8,8,800,16,32,0,1,3,0) in groups
    assert (9,29,800,18,64,0,1,3,0) in groups
    for p in range(8,2625):
        c=C(p)/p**2
        needed=limit(p) if p<=250 else 240
        assert 1+4*c*F(106,100)<min(F(1000,15)**2,F(needed,5)**2)
        if p<=250:
            low=F(0)
            if 15<=p<=83:
                assert c>165 and 1+4*165*F(106,100)<F(160,5)**2
                assert any(a<=p<=b and r==160 and (x,y,u,v,mode)==(10,20,0,1,1)
                           for a,b,r,x,y,u,v,mode,t in groups)
                low=F(165)/c
            if p>=47:
                assert limit_peak(p)>needed and limit_peak(p)>160
                assert low<=F(94,100)
            if p>=96:assert needed==160 and F(16,17)>F(94,100)
            if p<=14:assert needed==160
            if p>=84:assert needed==160
        else:low=F(0)
        q=[]
        for a,b,r,x,y,u,v,mode,t in groups:
            if a<=p<=b and r<=needed and mode in (0,2):
                if mode==2:
                    assert 47<=p<=250 and R(u)>=F(94,100) and t==limit_peak(p)
                q.append(tuple(map(R,(x,y,u,v))))
        tiled(q,10,20,low,1)
    for p in range(251,2623):
        q=[]
        assert 1+4*C(p)/p**2*F(106,100)<min(F(1000,48)**2,F(960,47)**2)
        for a,b,r,x,y,u,v,mode,t in bridge:
            if a<=p<=b and r<=96 and mode in (0,2):
                if mode==2:assert R(u)>=F(9,10) and t==240
                q.append(tuple(map(R,(x,y,u,v))))
        tiled(q,10,64,0,1)
    print("PASS high charts",len(groups),"transition charts",len(bridge))

def tasks():
    for p in range(8,251):
        yield ('direct' if p<=95 else 'middle'),p,p,1,160,(11 if p<=95 else 16),C(p),max(841,p*p),5
    for p in range(15,84):
        yield 'wide',p,p,161,limit(p),17,(C(p) if p<47 else F(94,100)*C(p)),165*p*p,7
    for p in range(47,84):
        yield 'shoulder',p,p,161,limit(p),15,C(p),F(94,100)*C(p),5
    for p in range(8,30):
        yield 'short',p,p,161,799,11,C(p),841,5
    for p in range(47,251):
        for P,W in subfamilies(p):
            yield 'peak',p,P,(161 if p<=95 else 101),limit_peak(p),45,upper[W],F(94,100)*C(p),5
    for p in range(251,2623):
        yield 'top',p,p,96,239,27,upper[p],F(90,100)*C(p),5

def rectangle_cover():
    # Analyse every P by dominance before using effective coverage to C(p).
    # Every k in each constant interval is accounted for, including the last infinite ray.
    n=0
    for p in range(8,2623):
        c=C(p);L=limit(p);J=limit_peak(p)
        low=F(max(841,p*p),c)
        cuts=sorted({1,96,101,161,240,800,L+1,J+1})
        left=F(94,100);left2=F(9,10)
        for k in cuts:
            for inside in (False,True):
                intervals=[]
                if p<=95 and k<=160:intervals.append((low,1))
                if 96<=p<=250 and k<=160:
                    intervals.append((low,F(16,17) if inside and k>=101 else 1))
                if 15<=p<=83 and 161<=k<=L:
                    intervals.append((F(165*p*p,c),left if p>=47 else 1))
                    if p>=47 and not inside:intervals.append((F(15,16),1))
                if 47<=p<=250 and inside and (161 if p<=95 else 101)<=k<=J:
                    intervals.append((left,1))
                if 251<=p and k<=95:intervals.append((0,1))
                if 251<=p and 96<=k<240 and inside:intervals.append((left2,1))
                # High rows. Their excluded short end is handled for all weights
                # by the short proof or the unscaled grid, and by the spline lemma.
                if 15<=p<=83 and k>=161:intervals.append((0,F(165*p*p,c)))
                if p<=46 and k>L:intervals.append((0,1))
                if 47<=p<=250 and k>L:
                    intervals.append((0,left if inside and k<=J else 1))
                if p>=251 and k>=240:intervals.append((0,1))
                if p>=251 and 96<=k<240:intervals.append((0,left2 if inside else 1))
                try:cover(intervals,low,1)
                except AssertionError:
                    print('uncovered',p,k,inside,intervals)
                    raise
                n+=1
    print("PASS all score ranges, in/out of length band and weight intervals",n)
def scalars():
    lines=[]
    counts=Counter()
    bounds=[0]*4
    for name,p,P,L,K,b,cap,low,d in tasks():
        assert cap>low
        q=F(b+1,b);end=1
        while low*q**end<cap:end+=1
        den=10**d
        num=int(cap*den)
        assert cap==F(num,den)
        val=str(num//den)+'.'+str(num%den).zfill(d)
        M=6 if name=='top' else 7
        lines.append(f'{p} {P} {L} {K} {b} {val} 0 {end} {end} {M} {num} {den}')
        assert end+M<=105 and cap/q**(end+M)>F(2,5)*p*p
        assert cap*q**M<4000*p*p
        if name=='short':
            assert cap*q**M<4000000
            cells=short_count(K)
            nmax=13*K//5+p
        elif name in ('peak','top'):
            assert F(b,b+1)>=F(20,21)
            cells=count(p,K,L)
            nmax=p*(27*(K+1)//100+2)
            assert p>=47 and K<=800
        else:
            cells=cell_count(p,K,L)
            nmax=p*(3*K+7)
        assert K<=800 and p**(2*K+6)<10**3000 and nmax<=175000
        assert (K+2)*p<=635000 and nmax<=1013*p
        if name=='short':assert nmax<=2110
        counts[name]+=cells*end-(count(p,160,101) if name=='middle' else count(p,K,161) if name=='shoulder' else 0)
        bounds=[max(x,y) for x,y in zip(bounds,(end+M,(K+2)*p,nmax,K))]
    for name,c in sorted(counts.items()):print(name,c,'segments')
    print("totals",sum(counts.values()),"max index, (K+2)*p, length, score",*bounds,flush=True)
    with tempfile.TemporaryDirectory() as d:
        exe=compile_binary('window_fp',d)
        r=subprocess.run([str(exe)],input='\n'.join(lines)+'\n',text=True,capture_output=True)
        print(r.stdout.strip(),r.stderr.strip(),flush=True)
        r.check_returncode()
        assert 'square root '+str(len(lines))+' ' in r.stdout
if __name__=='__main__':
    if not __debug__:raise SystemExit("use assertions")
    critical_table()
    high_cover()
    rectangle_cover()
    scalars()
