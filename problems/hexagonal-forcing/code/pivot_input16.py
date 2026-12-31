"""Write the input for the optional order16.cpp search to stdout."""
import json
from pathlib import Path

from lean57 import shelling
from lean_spectra import tables


def problem(cells):
    dy = 2 - min(y for x, y in cells)
    poly = shelling({(x + 2, y + dy) for x, y in cells})
    _, _, (poset, order, up, down) = tables(poly)
    assert 1 <= poset.n <= 128
    print(poset.n)
    for i in range(poset.n):
        for matrix in (up, down):
            ids = [j for j in range(poset.n) if (matrix[i] >> j) & 1]
            print(len(ids), *ids)
    for c, d in [(3, 1), (1, 3), (-1, 3), (-3, -1), (-1, -3), (1, -3)]:
        def key(i):
            return min(c * x + d * y for x, y in poset.blocks[order[i]])
        print(*sorted(range(poset.n), key=key))


if __name__ == '__main__':
    path = Path(__file__).resolve().parents[1] / 'data/sixteen.json'
    doc = json.loads(path.read_text(encoding='utf-8'))
    for value in doc['shapes'] + doc['paired']:
        problem(value['cells'])
