"""Centred cubic and quartic moments on the original optimal-shape catalogues.

Coordinates represent x + y*z, with z*z = z-1. The raw sums are enough
to evaluate all centred moments in one pass. Checks on the whole archive
are independent of the order-nine placement certificates.
"""
import argparse
import gzip
import heapq
import json
import tempfile
from collections import Counter
from itertools import groupby
from pathlib import Path
from contact_symmetry import symmetries

DATA = Path(__file__).resolve().parents[1] / 'data'
COUNTS = {3: 4, 4: 8, 5: 232, 6: 4309, 7: 167, 8: 2101,
          9: 82017, 10: 2210800, 11: 35561, 12: 792236}
MOD = 2147483618


def product(p, q):
    a, b = p
    c, d = q
    return a*c-b*d, a*d+b*c+b*d


def norm2(v):
    a, b = v
    return a*a+a*b+b*b


def mix(*terms):
    return tuple(sum(c*v[i] for c, v in terms) for i in (0, 1))


def moments(points):
    """Return the centred sums of degrees 3 and 4 divided by n.

    The centred vector is n*p - sum(points). Division by n is exact
    by the binomial expansion. Lean uses the undivided sums.
    """
    X = Y = U = V = A = B = C = D = 0
    for x, y in points:
        X += x
        Y += y
        a, b = x*x-y*y, y*(2*x+y)
        U += a
        V += b
        A += a*x-b*y
        B += a*y+b*x+b*y
        C += a*a-b*b
        D += b*(2*a+b)
    z, g, h = (X, Y), (U, V), (A, B)
    z2 = product(z, z)
    n = len(points)
    q = mix((n*n, h), (-3*n, product(z, g)), (2, product(z, z2)))
    r = mix((n**3, (C, D)), (-4*n*n, product(z, h)),
            (6*n, product(z2, g)), (-3, product(z2, z2)))
    return q, r


def signature(points):
    q, (a, b) = moments(points)
    key = len(points)**2 * norm2((a, b)) % MOD
    return key, a*b*(a+b) == 0, q == (0, 0)


def archives(k):
    n = (35*k-14)//4
    small = k < 9
    folder = DATA / ('optimal' if small else 'trees')
    for path in sorted(folder.glob(f'k{k}_*.' + ('txt.gz' if small else 'bin.gz'))):
        tag = path.name.split('.')[0].split('_')[1]
        with gzip.open(path, 'rb') as stream:
            if small:
                for i, line in enumerate(stream, 1):
                    pts = [tuple(map(int, p.split(b':'))) for p in line.split()]
                    if not pts:
                        assert k == 6 and tag == 'F-5-5'
                        continue
                    assert len(pts) == n
                    yield tag, i, pts
            else:
                i = 0
                while row := stream.read(2*n):
                    i += 1
                    assert len(row) == 2*n
                    yield tag, i, list(zip(row[::2], (v-128 for v in row[1::2])))


def rows(path):
    with path.open(encoding='ascii') as stream:
        for line in stream:
            value, tag, i = line.split()
            yield int(value), tag, int(i)


def analyse(k, check_all=False):
    counts, groups, types = Counter(), {}, Counter()
    example = {}
    # Use small sorted runs even for the two million order-ten records.
    with tempfile.TemporaryDirectory() as name:
        files, block = [], []

        def flush():
            if not block:
                return
            files.append(Path(name) / str(len(files)))
            with files[-1].open('w', encoding='ascii') as f:
                for value, group, row in sorted(block):
                    print(value, group, row, file=f)
            block.clear()

        for tag, i, pts in archives(k):
            triple, v = moments(pts)
            a, b = v
            value = norm2(v)
            block.append((value, tag, i))
            if len(block) == 24000:
                flush()
            rev = a*b*(a+b) == 0
            half = triple == (0, 0)
            counts['zero_quartic'] += value == 0
            rot, mirror = [0], []
            if rev or half or check_all:
                rot, mirror = symmetries(pts)
                assert not value or set(rot) <= {0, 3}
                assert rev or not mirror
                assert half or 3 not in rot
            pair = (int(bool(mirror)), int(3 in rot))
            kind = {(0, 0): 'trivial', (0, 1): 'half',
                    (1, 0): 'mirror', (1, 1): 'half_and_mirrors'}[pair]
            if len(rot) > 2:
                kind = ('dihedral_' if mirror else 'cyclic_') + str(len(rot))
            types[kind] += 1
            groups.setdefault(tag, Counter())[kind] += 1
            counts['classes'] += 1
            counts['direct'] += 1 if mirror else 2
            tests = {'quartic_false_mirror': rev and not mirror,
                     'cubic_false_half': half and 3 not in rot,
                     'cubic_false_mirror': product(triple, triple)[1] == 0 and not mirror}
            for field, yes in tests.items():
                counts[field] += yes
                if yes:
                    example.setdefault(field, [tag, i])
        flush()
        assert counts['classes'] == COUNTS[k]
        distinct = 0
        largest = 0
        for _, entries in groupby(heapq.merge(*map(rows, files)), key=lambda x: x[0]):
            group = list(entries)
            largest = max(largest, len(group))
            distinct += 1
            if len(group) > 1:
                example.setdefault('quartic_norm_collision', [list(x[1:]) for x in group[:2]])
        counts['quartic_norms'] = distinct
        counts['largest_norm_fibre'] = largest
    return dict(k=k, counts=counts, symmetry=types, groups=groups, example=example)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    parser.add_argument('--all-motions', action='store_true',
                        help='Also check all twelve motions of every regular entry.')
    parser.add_argument('orders', nargs='*', type=int, metavar='K')
    args = parser.parse_args()
    for k in args.orders or COUNTS:
        record = analyse(k, args.all_motions)
        text = json.dumps(record, sort_keys=True, indent=2) + '\n'
        path = DATA / 'moments' / f'k{k}.json'
        if args.write:
            path.parent.mkdir(exist_ok=True)
            path.write_text(text, encoding='utf8', newline='\n')
        assert text == path.read_text(encoding='utf8')
        print(k, dict(record['counts']), dict(record['symmetry']), flush=True)


if __name__ == '__main__':
    main()
