"""Look up a free or oriented optimum of order nine using integer moments.

A match is returned only after a separate, exact 75-coordinate check. The
theorems on the residue and the extra bit require both inputs to be optimal.
"""
import argparse
import csv
import gzip
import json
import sys
from shape_moments import DATA, moments, norm2, MOD

TAGS = {'HD': 'F-6-10', 'HE': 'F-8-8', 'SE': '6-6-8', 'ES': '6-6-8',
        'FS': 'F-5-6-6', 'SF': 'F-5-6-6', 'SB': 'F-F-2-6-6', 'TR': 'F-F-2-6-6'}


def records():
    with (DATA/'nine_join.csv').open(encoding='ascii') as stream:
        for row in csv.DictReader(stream):
            yield row


def get_record(row):
    group = TAGS[row['family']]
    filename = DATA/'trees'/('k9_'+group+'.bin.gz')
    with gzip.open(filename, 'rb') as stream:
        stream.seek(150*(int(row['archive_row'])-1))
        b = stream.read(150)
    assert len(b) == 150
    return list(zip(b[::2], (y-128 for y in b[1::2])))


def codes(X):
    c, q = moments(X)
    a, b = q
    hand = a*b*(a+b)
    free = len(X)**2 * norm2(q) % MOD
    return free, 2*free+int(hand>0), hand==0, c==(0, 0)


def moved(X, rev, turns, x0=0, y0=0):
    points = [(y,x) for x,y in X] if rev else list(X)
    for _ in range(turns):
        points = [(-y,x+y) for x,y in points]
    return [(x+x0,y+y0) for x,y in points]


def motions(X, Y):
    """Return exact motions from the archived representative X to input Y."""
    x0, y0 = min(Y)
    target = set(Y)
    for rev in (False, True):
        for i in range(6):
            x, y = min(moved(X,rev,i))
            if set(moved(X,rev,i,x0-x,y0-y)) == target:
                yield dict(swap_axes=rev, turns=i, translate=[x0-x,y0-y])


def lookup(cells):
    if len(cells)!=75 or any(len(p)!=2 or any(type(v)!=int for v in p) for p in cells):
        raise ValueError('Expected 75 pairs of integer axial coordinates')
    X = [tuple(p) for p in cells]
    if len(set(X))!=75:
        raise ValueError('Repeated cell')
    value, signed, mirror, half = codes(X)
    for row in records():
        if int(row['quartic'])!=value:
            continue
        A = get_record(row)
        exact = list(motions(A,X))
        if not exact:
            continue
        assert mirror==bool(int(row['mirror'])) and half==bool(int(row['half']))
        assert (codes(A)[1]==signed) == any(not e['swap_axes'] for e in exact)
        return dict(free=value,direct=signed,mirror=mirror,half=half,family=row['family'],
                    group=TAGS[row['family']],archive_row=int(row['archive_row']),
                    from_archive=exact)
    return None


def example(value):
    for row in records():
        if int(row['quartic'])==value:
            return get_record(row)
    raise ValueError('No such class in the order-nine catalogue')


def test():
    found = set()
    for row in records():
        tp = row['mirror'],row['half']
        if tp not in found:
            found.add(tp)
            A = get_record(row)
            k, s, m, h = codes(A)
            assert k==int(row['quartic'])
            motions_at_A=list(motions(A,A))
            assert len(motions_at_A)==1+m+h
            for rev in (False,True):
                for i in range(6):
                    B=moved(A,rev,i,10**30,-868)
                    assert codes(B)==(k,s^int(rev and not m),m,h)
                    assert len(list(motions(A,B)))==len(motions_at_A)
            one=lookup(B)
            assert one and one['direct']==codes(B)[1]
            if len(found)==3:
                break
    assert found=={('0','0'),('1','0'),('0','1')}
    bad=[(i,0) for i in range(75)]
    assert lookup(bad) is None
    print('Checked 36 motions, three symmetry types, and an unrelated strip')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    g=p.add_mutually_exclusive_group(required=True)
    g.add_argument('--free',type=int,metavar='ID',help='Output the archived coordinates as JSON')
    g.add_argument('--stdin',action='store_true',help='Read a JSON array of [x,y] pairs')
    g.add_argument('--test',action='store_true')
    args=p.parse_args()
    if args.test:
        test()
    elif args.free is not None:
        print(json.dumps(example(args.free)))
    else:
        print(json.dumps(lookup(json.load(sys.stdin)),indent=2))


if __name__=='__main__':
    main()
