"""Deduplicate the proved small-parameter cases and verify every finite endpoint."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q

from critical import bracket
from two_search_tip_check import entries as tip_entries
from two_search_check import GROUPS, entries, record, verify_endpoint


def bounded():
    for key in GROUPS:
        yield from entries(key)
    for k in (2,3):
        yield 1,k,3,3,None,*bracket(1,4,9)
    for key in ("_mid","_fill"):
        for fields in record(key)[1:]:
            if not fields[0].isdecimal():
                break
            p,j = map(int,fields[:2])
            if key == "_mid":
                lo,hi = fields[3:5]
            else:
                if fields[4] != "1":
                    continue
                lo,hi = fields[2:4]
            for k in (j-1,j):
                yield p,k,j,j,None,Q(lo),Q(hi)


def decimal(q):
    v = q*10**9
    assert v.denominator == 1
    a,b = divmod(v.numerator,10**9)
    return f"{a}.{b:09}"


def inventory():
    cases = {}
    for item in bounded():
        verify_endpoint(item)
        p,k,j,score,n,lo,hi = item
        tag = "long" if n is None else ("IV" if p==1 else "III")
        row = tag,score,n or "inf",decimal(lo),decimal(hi)
        assert cases.setdefault((p,k),row) == row
    assert len(cases)==376
    for p,k,j,score,n,lo,hi in tip_entries():
        assert p == 1 and 36 <= k <= 351 and j == score and (p,k) not in cases
        cases[p,k] = "IV",score,n,decimal(lo),decimal(hi)
    assert len(cases)==692
    rays = [(1,1), (2,1), (7,5), (7,7)]
    rays.extend((p,k) for p in range(3,8) for k in range(1,4))
    for p,k in rays:
        assert (p,k) not in cases
        cases[p,k] = "ray","-","-","-","-"
    assert sum(1 for p,k in cases if k<=15 and k+1-k%2>p)==112
    assert len(cases) == 711
    assert all((p,k) in cases for p in range(1,8)
               for k in range(1,p+1) if k+1-k%2 <= p)
    return cases


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("pair",type=int,nargs="*",metavar="index")
    args=parser.parse_args()
    rows=inventory()
    if args.pair:
        key=tuple(args.pair)
        if key not in rows:
            parser.error("Expected one pair P K covered by 07-small.md")
        rows={key:rows[key]}
    count=Counter()
    print("P K trigger score length lower upper")
    for (p,k),row in sorted(rows.items()):
        print(p,k,*row)
        count[row[0]]+=1
    print("PASS distinct pairs",len(rows),"counts",*sorted(count.items()))


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    main()
