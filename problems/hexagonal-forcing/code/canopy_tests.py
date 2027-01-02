"""Minimum side tests on all recoverable orders, with or without an order label."""
from functools import lru_cache
from pathlib import Path
import json
from estuary_tests import orders as small,rows as old,edges,solutions
from canopy import orders as extra,compact

orders=small+extra


@lru_cache(None)
def rows(k):
    return old(k) if k in small else compact(k)[0]


def groups(tag):
    a=[rows(k) for k in orders]
    if tag=='informed':return a
    if tag=='uninformed':return [sum(a,[])]
    return [rows(tag)]


@lru_cache(None)
def table(tag):
    d=edges(groups(tag))
    red=sorted([s for s in d if not any(t<s for t in d)],key=lambda s:(len(s),sorted(s)))
    return d,red,solutions(red)


def record(tag):
    _,e,S=table(tag)
    return dict(tag=tag,trees=sum(map(len,groups(tag))),width=len(S[0]),
                choices=S,mandatory=sorted(set.intersection(*map(set,S))),
                differences=[sorted(x) for x in e])


def main():
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--write',action='store_true')
    data=[record(k) for k in (*extra,'informed','uninformed')]
    for u in data:
        print(u['tag'],u['trees'],u['width'],len(u['choices']),u['mandatory'])
    s=json.dumps(data,indent=2)+'\n'
    f=Path(__file__).resolve().parents[1]/'data/canopy_tests.json'
    if p.parse_args().write:f.write_text(s,encoding='utf8',newline='\n')
    assert s==f.read_text('utf8')


if __name__=='__main__':
    main()
