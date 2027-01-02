"""Integer certificates for 10-axis.md. Continuous enclosure in reciprocal p."""
from fractions import Fraction as Q
from pathlib import Path

from axis_bridge import exp_pair, invroot, odd, prove_density, floor_q

BANDS = (
    (55, 280, 514, 782, 14386, 14879, 5001, 9463),
    (60, 260, 449, 686, 14215, 14714, 4958, 9456),
    (65, 240, 388, 595, 14035, 14537, 4914, 9448),
    (70, 220, 331, 510, 13841, 14348, 4865, 9439),
    (80, 210, 304, 470, 13730, 14240, 4838, 9434),
    (90, 190, 253, 394, 13506, 14024, 4781, 9423),
    (100, 180, 230, 358, 13388, 13905, 4751, 9417),
    (125, 160, 185, 291, 13123, 13651, 4684, 9402),
    (150, 146, 157, 248, 12925, 13457, 4630, 9390),
    (175, 138, 142, 224, 12804, 13333, 4604, 9383),
    (200, 134, 134, 213, 12734, 13271, 4585, 9379),
    (225, 130, 127, 202, 12669, 13207, 4567, 9374),
)


def y_lower(x,m):
    return m*invroot(4*x)*(1-Q(1,24*x))


def slope_upper(x,m):
    y = y_lower(x,m)
    t = exp_pair(2*y)[0]
    return Q(m*m,m+1)*(1+Q(1,4*x))*y*(t+1)/(t-1)*4*t/(t-1)**2


def check_band(band):
    p,m,a,c,t0,t1,y0,cap = band
    y0 = Q(y0,1000)
    cap = Q(cap,10000)
    q = Q(m,m+1)
    assert m>=126 and 118 <= a < c <= 2000
    assert y_lower(c,m) > 4
    assert slope_upper(a,m) < Q(".03")
    assert slope_upper(c,m) < Q(".26")
    assert 1-Q(1,3*4*c)-Q(1,m)*Q(4,100) > Q(".998")
    assert Q(1,4*c) <= Q(".04")**2
    assert q*m*Q(".998")*4*y0 > Q(".25")*exp_pair(2*y0)[1]
    assert (q-cap)*Q(".998")*y0 > Q(".25")
    assert cap < Q(m-1,m)

    def trial(left,right,t,target):
        try:
            return prove_density(t,left,right,target,p)
        except ArithmeticError:
            if right-left<Q(1,256):
                raise
            middle=(left+right)/2
            return trial(left,middle,t,target)+trial(middle,right,t,target)

    early=late=0
    for i in range(256):
        left = a+Q(i*(c-a),256)
        right = a+Q((i+1)*(c-a),256)
        t = (t0+Q(i*(t1-t0),256))/1000
        target = min(Q(m-1,m),floor_q(odd(m-1,right)))
        early += trial(left,right,t,target)
    end = c*Q(p+1,p)**2
    for i in range(32):
        left,right = (c+u*(end-c)/32 for u in (i,i+1))
        late += trial(left,right,Q(t1,1000),cap)
    print("PASS density",p,m,a,c,early,late,flush=True)


def odd_slope(m,x):
    # (a,b) = (C_(j-1), C_j), (u,v) the derivatives multiplied by x.
    a,b = Q(1),Q(1)
    u,v = Q(0),Q(0)
    for _ in range(1,m-1):
        a,b,u,v = b,b+x*a,v,v+x*(u+a)
    return Q(m*m,m+1)*x**(m-1)/b**2*(m-1-2*v/b)


def initial_only():
    table = {}
    for row in Path(__file__).with_name("window_contacts.txt").read_text(encoding="utf8").splitlines():
        p, _, _, _, bound = map(int,row.split())
        table[p] = bound
    limits = (186,182,178,176,172,170,166,164,162,158,156,154,152,150,148,146,
              144,144,142,140,138,138,136,134,134,132,132,130,128,128,126,126)
    count = 0
    for p,top in enumerate(limits,55):
        x = Q(table[max(56,p)],100000*p*p)
        for m in range(126,top+1,2):
            assert m-1>p and odd_slope(m,x) > Q(1,4)
            assert odd_slope(m,x+Q(1,100000*p*p)) < Q(m*(p+1),m+1)
            count += 2
    assert count==804
    print("PASS steep reference from the common endpoint, pairs",count)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    initial_only()
    for entry in BANDS:
        check_band(entry)
