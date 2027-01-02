"""Checked order-fourteen counterexamples and open-end witnesses."""
import json
from lean_centre12 import OUTPUT, ROOT, check
from lean_junctions import from_record, make


def main():
    for row in json.loads((ROOT/'data'/'twins14.json').read_text('utf8')):
        name='Harbor14'+row['id']
        sample=from_record(row)
        print(name,len(sample[6]),len(sample[-1]),sum(sample[5]))
        for part,text in make(*sample,family=name):
            assert part not in OUTPUT
            OUTPUT[part]=text.replace('code/lean_junctions.py','code/lean_harbor.py')


if __name__=='__main__':
    check(main)
