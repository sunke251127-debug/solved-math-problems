"""08-tail.md 的有理常数检查。仅用标准库与已有的指数外包。"""
from fractions import Fraction as Q
from two_derivative_middle import exp_box

P = 10000
v = Q(1, P)
s = 124
m = 126
x = Q(".021")
t = 21*v


def variance_gain():
    assert Q(125, 124)/(2-Q(125, 124)*v) < Q(".54")
    gain = Q(123, 124)*(1-v*v)*exp_box(Q("-.27"))[0]/24
    assert gain > Q(".03")
    a = Q(125, 124)*(1+v)/2+v
    assert a < Q(".505")
    assert 1/(1-a/3) < Q("1.21")
    assert Q(".06")/(1+Q(".03")/9) > Q(".059")
    assert Q("1.21")/Q(".059") < 21
    assert a/(1-a*t) < Q(".51")
    assert Q(".059")-Q(".51")*v > Q(".058")
    assert 1/(4*Q(".058")) < 5
    assert 5/(1-5*v*v) < 6
    assert 5*v < 2
    assert 1+6*v*v*(1+Q(1, m)) < Q("1.000001")
    print("one-single gain floor *10^6", gain*10**6//1)
    print("effective log-weight increase <= vt-.058t^2 <= 5v^2 if positive")


def reference():
    assert 4*605*x*x > 1
    assert 1-x*x/3 > Q(".999")
    assert 1-Q(".90")*(m+1)/m > Q(".092")
    assert ((1/Q(".092")+Q(1, m))*(1+2*v)+x*x*v)/Q(".999") < 11
    assert 11*v < Q(1, 900)
    assert Q("1.000001")/900+v*v < Q(1, 800)
    assert 1-Q(5, 2)*v*v > Q(".99")
    assert Q(".99")/900 == Q(".0011")
    assert exp_box(20)[0] > 3
    assert 9/(1-x*x) < 10
    assert 10*11 < exp_box(10)[0]
    assert Q(".0001")*P*P > 1 and exp_box(1)[0] > 2
    print("D<=.90 implies y<=11P; near rows imply mu<=P^2/800 or a negligible T")


def row_order():
    assert Q(1, 3)-v*v > Q(1, 4)
    em, ep = exp_box(3)
    assert ((ep+1/em)/2)**2 < Q(1, 1)/Q(".009")
    assert Q(".009")*P/4 > 1+2*v
    assert 1-x/m > Q(".99")
    assert 1+1/Q(".99") < Q("2.02")
    tanh3 = (em*em-1)/(em*em+1)
    assert 2*(1-x*x)*tanh3 > Q("1.95")
    assert Q("1.95")-Q("2.02")/3 > Q("1.2")
    assert 2*(1+x)*exp_box(2*x)[1] < 3
    assert 3*(1+x*m) < Q("1.2")*Q(".99")*m*m
    w = Q(1, 50)
    assert 4*605*(w/(1-w*w/6))**2 < 1
    assert exp_box(12)[0] > 50*200
    print("row order: m T decreases faster than |J'| when m sigma>=3")


def diagonal():
    assert (Q(125+3, 124)+v)*t < Q(".01")
    assert Q(126, 248)/Q(".99")**2 < 1
    assert 1/Q(".99") < 2
    assert 4/(1-4*t)+t < 5
    assert (5+2*v)/(1-2*t) < 6
    assert Q(125, 248)/Q(".99") < 1
    assert exp_box(Q(".54"))[1] < 2
    assert 1-8*t-4*v > Q(".98")
    print("diagonal mean correction <=8t+2 beta with beta<=2v")


def final():
    assert 1-2*v-4*v*v > 0
    assert Q(5, 800) < Q(".5")
    assert Q(".058")-Q(2, 800) > Q(".055")
    assert Q(".055")-8/(Q(".9")*P) > Q(".05")
    assert Q(".9")*800 > 42
    assert Q(".9")-1+8*t+4*v < Q("-.08")
    assert v < Q(".268")
    print("strict log-ratio deficit >=.05 T t^2 in the critical case")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("请开启断言")
    variance_gain()
    reference()
    row_order()
    diagonal()
    final()
