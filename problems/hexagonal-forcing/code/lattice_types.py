"""Construct and check all lattice stabilizer types of minimum benzenoids.

Use --order K to list labels and --order K --label LABEL to print a
normalised shape with its exact affine stabilizer. The affine convention
is (x,y) -> translation + R^turn S^mirror (x,y), with R(x,y)=(-y,x+y)
and S(x,y)=(y,x). This is also the convention of PointGroup.Model in Lean.
"""
import argparse
from collections import Counter
import json
from shape_moments import DATA, COUNTS, archives
from symmetry_types import allowed, build, preserves, TYPES

LABELS = ('C1', 'Cs-exchange', 'Cs-preserve', 'C2-face', 'C2-edge',
          'D2-face', 'D2-edge', 'C3', 'D3', 'D6')
PATH = DATA/'grid_types.json'


def labels(k):
    at_cell = k == 2 or k % 8 in (1, 4, 6, 7)
    ans = []
    for kind in allowed(k):
        if kind == 'Cs':
            ans.append(kind+'-exchange')
            if preserves(k):
                ans.append(kind+'-preserve')
        elif kind in ('C2', 'D2'):
            ans.append(kind+('-face' if at_cell else '-edge'))
        else:
            ans.append(kind)
    return ans


def linear(i, mirror, x, y):
    if mirror:
        x, y = y, x
    for _ in range(i % 6):
        x, y = -y, x+y
    return x, y


def matrices():
    for rev in range(2):
        for i in range(6):
            if not (i or rev):
                continue
            a, c = linear(i, rev, 1, 0)
            b, d = linear(i, rev, 0, 1)
            yield (i, rev), a, b, c, d


MATRICES = tuple(matrices())


def motions(P):
    n = len(P)
    X, Y = sum(x for x, y in P), sum(y for x, y in P)
    fixed = {(0, 0): (0, 0)}
    pts = None
    for tag, a, b, c, d in MATRICES:
        # Any stabilizer fixes the centroid. This determines its translation.
        u = X-a*X-b*Y
        if u % n:
            continue
        v = Y-c*X-d*Y
        if v % n:
            continue
        dx, dy = u//n, v//n
        if pts is None:
            pts = set(P)
            assert len(pts) == n
        if all((a*x+b*y+dx, c*x+d*y+dy) in pts for x, y in P):
            fixed[tag] = dx, dy
    return fixed


def classify(H):
    axes = [i for i, m in H if m]
    r = len(H)-len(axes)
    name = TYPES[r, len(axes)]
    if name == 'Cs':
        return name+('-exchange' if axes[0] % 2 else '-preserve')
    if name in ('C2', 'D2'):
        x, y = H[3, 0]
        if axes:
            assert {a % 2 for a in axes} == {0, 1}
        return name+('-edge' if x % 2 or y % 2 else '-face')
    if name == 'D3':
        assert sorted(axes) == [1, 3, 5]
    assert name in LABELS, H
    return name


def model(label):
    name = label.split('-')[0]
    r, m = next(k for k, v in TYPES.items() if v == name)
    edge = label.endswith('-edge')
    ref = 5 if edge else 0 if label == 'Cs-preserve' else 1
    rule = {}
    for mirror in range(1+int(m > 0)):
        for i in range(0, 6, 6//r):
            j = (ref-i) % 6 if mirror else i
            a, b = linear(j, mirror, int(edge), 0)
            assert (int(edge)-a) % 2 == b % 2 == 0
            rule[j, mirror] = ((int(edge)-a)//2, -b//2)
    return rule


def origin(P, H, label):
    if label.endswith('-edge'):
        x, y = H[3, 0]
        for i in range(3):
            a, b = linear(i, 0, 1, 0)
            if (x-a) % 2 == (y-b) % 2 == 0:
                u, v = (x-a)//2, (y-b)//2
                assert (u, v) in P and (u+a, v+b) in P
                return u, v, -i
        raise AssertionError(H)
    if label == 'C1':
        return (*min(P), 0)
    axes = [i for i, m in H if m]
    j = 0
    if axes:
        ref = 0 if label == 'Cs-preserve' else 1
        j = next(t for t in range(3) if (ref-2*t) % 6 in axes)
    if label.startswith('Cs'):
        i, = axes
        a, b = H[i, 1]
        u, v = ((a, 0), (-b, 0), (0, a), (0, a), (b, 0), (0, -a))[i]
    else:
        x, y = sum(a for a, b in P), sum(b for a, b in P)
        assert x % len(P) == y % len(P) == 0
        u, v = x//len(P), y//len(P)
        assert (u, v) in P
    return u, v, j


def standard(P):
    H = motions(P)
    label = classify(H)
    if len(H) == 1:
        u, v = min(P)
        return label, sorted((x-u, y-v) for x, y in P)
    u, v, j = origin(P, H, label)
    Q = sorted(linear(j, 0, x-u, y-v) for x, y in P)
    assert motions(Q) == model(label), (H, label, motions(Q))
    return label, Q


def example(k, label):
    if label not in labels(k):
        raise ValueError('Available labels at this order: '+', '.join(labels(k)))
    name = label.split('-')[0]
    P = build(k, name, label.split('-')[1] if name == 'Cs' else None)
    got, Q = standard(P)
    assert label == got
    poses = [dict(turn=i, mirror=bool(m), translation=p)
             for (i, m), p in sorted(model(label).items())]
    return dict(order=k, label=label, cells=Q, stabilizer=poses)


def test():
    seen, count = set(), 0
    coarse, fine = Counter(), Counter()
    for k in range(1, 101):
        if 4 <= k <= 51:
            coarse[len(allowed(k))] += 1
        if 5 <= k <= 52:
            fine[len(labels(k))] += 1
        if k >= 5:
            assert labels(k) == labels(k+48)
        for label in labels(k):
            d = example(k, label)
            P = d['cells']
            assert motions(P) == model(label)
            if k <= 12:
                for i in range(6):
                    for m in range(2):
                        Q = [linear(i, m, x+7, y-9) for x, y in P]
                        got, T = standard(Q)
                        assert got == label and motions(T) == model(label)
            seen.add(label)
            count += 1
        if k == 5:
            assert len(seen) == 9
        if k == 6:
            assert seen == set(LABELS)
    assert coarse == {3: 23, 4: 21, 5: 2, 6: 2}
    assert fine == {3: 10, 4: 15, 5: 19, 6: 2, 7: 2}
    print('Verified full affine stabilizers for', count, 'examples and all', len(seen), 'models.')


def census():
    results = {}
    for k in range(1, 13):
        counts = Counter()
        if k < 3:
            shapes = [build(k, allowed(k)[0])]
        else:
            shapes = (pts for tag, i, pts in archives(k))
        for pts in shapes:
            H = motions(pts)
            lab = classify(H)
            if len(H) > 1:
                assert standard(pts)[0] == lab
            counts[lab] += 1
        assert sum(counts.values()) == COUNTS.get(k, 1)
        assert set(counts) == set(labels(k))
        print(k, dict(counts), flush=True)
        results[str(k)] = {t: counts[t] for t in LABELS}
    return json.dumps(results, indent=2)+'\n'


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    g = p.add_mutually_exclusive_group(required=True)
    g.add_argument('--test', action='store_true')
    g.add_argument('--order', type=int)
    g.add_argument('--census', action='store_true')
    p.add_argument('--label', choices=LABELS)
    p.add_argument('--write', action='store_true')
    args = p.parse_args()
    if args.write and not args.census:
        p.error('--write requires --census')
    if args.label and args.order is None:
        p.error('--label requires --order')
    if args.test:
        test()
    elif args.census:
        body = census()
        if args.write:
            PATH.write_text(body, encoding='ascii', newline='\n')
        assert PATH.read_text('ascii') == body, PATH
    else:
        try:
            print(json.dumps(example(args.order, args.label) if args.label else labels(args.order)))
        except ValueError as err:
            p.error(str(err))
