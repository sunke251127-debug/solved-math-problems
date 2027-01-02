"""Rational side conditions in the large-tilt estimate and long-strip proof."""
from fractions import Fraction as Q
from strip_bounds import expneg, expup, long_bounds, short_bounds


def short(upper=73):
    short_bounds(381288, upper, Q(2002,1000), 96, 190, 75)
    print("PASS short: p>=381288, k>=100, n/k<=p/96, K split at 10^20")
def long():
    v=Q(1,10000)
    long_bounds(v, Q(15,10000))
    assert Q(52,1000)*expup(Q(104,1000))<Q(6,100)
    assert 1/Q(101)-Q(52,100)*v>Q(9,1000)
    assert Q(13,10)*2000*2001*v*101*expneg(18)<Q(1,10)
    print("PASS long: p>=10000, lambda<=100, u>=5r/2+4")
if __name__=="__main__":short();long()
