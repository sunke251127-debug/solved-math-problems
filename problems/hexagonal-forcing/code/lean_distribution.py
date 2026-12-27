"""Generate small aggregate checks, plus two pairs where restrictions fail.
The aggregate statements are proved from the in-kernel list of representatives.
The CSV, including its coefficients, only suggests the target summaries.
"""
import argparse
import csv
import gzip
from collections import Counter
from lean_banks import STORE, opt_order, witness_shape
from lean_shapes import FOLDER, points, arr
from lean_spectra import HEADER, END, instance

def inventory(k):
    with gzip.open(STORE/f'spectra{k}.csv.gz','rt',encoding='ascii') as f:
        table=list(csv.DictReader(f))
    ps=[r['force_counts'] for r in table]
    mass=Counter(int(r['maximum_sets']) for r in table)
    counts=list(dict.fromkeys(reversed(ps)))[::-1]
    n=len(ps)
    vals=[]
    for p in counts:
        m=sum(int(x.split('=')[1]) for x in p.split())
        assert mass[m]==ps.count(p)
        vals.append(f'({m},{mass[m]})')
    length=len(vals)
    lo,hi=min(mass),max(mass)
    big=max(mass.values())
    return f"""import ShelfSummary
import Bank{k}Data

/-! Aggregate facts on the actual list. Each reduction uses the kernel. -/
namespace Hex.Honey.Grow
open Frontier
set_option maxRecDepth 20000
set_option maxHeartbeats 24000000

def rows{k} : List (ℕ × ℕ) := {arr(vals)}

theorem summarize{k} (v : Witnesses bank{k} {k} {n}) : Summary bank{k} {k} {n} rows{k} := by
  refine ⟨v,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem limits{k} : rows{k}.length={length} ∧ ({lo},{mass[lo]}) ∈ rows{k} ∧ ({hi},{mass[hi]}) ∈ rows{k} ∧
    (∀ w ∈ rows{k}, {lo} ≤ w.1 ∧ w.1 ≤ {hi} ∧ 1 ≤ w.2 ∧ w.2 ≤ {big}) ∧
    (∃ m ∈ rows{k}, m.2={big}) := by
  decide +kernel

end Hex.Honey.Grow
"""

def sample(tag,nums):
    begin=HEADER.replace('import SmallData','import Collision').replace('lean_spectra.py','lean_distribution.py')
    bodies=[begin]
    with gzip.open(STORE/f'k6_{tag}.txt.gz','rt',encoding='ascii') as f:
        ls=list(f)
    for number in nums:
        L=witness_shape([tuple(map(int,p.split(':'))) for p in ls[number-1].split()])
        label=f'sixRow{number}'
        b,p,n=instance(label,L,choose_order=opt_order)
        bodies.append(f'\n-- k6_{tag}.txt.gz, row {number}\ndef {label} : List Pt := {points(L)}')
        bodies.append(b)
        bodies.append(f"""
theorem {label}_best : Optimal {label}.toFinset 6 :=
  {label}_checked.best (((main_result.2.2 6 (by decide)).1).trans (by decide)).symm rfl
""")
        print(tag,number,n,'rows',p)
    return '\n'.join(bodies+[END])

def generate():
    ap=argparse.ArgumentParser()
    ap.add_argument('--write',action='store_true')
    a=ap.parse_args()
    certs={'Rows5':inventory(5),'Rows7':inventory(7),
           'FirstThree':sample('F-4-6',[10,37]),'SameMass':sample('12',[68,99])}
    for nm,text in certs.items():
        f=FOLDER/(nm+'.lean')
        if a.write:
            f.write_text(text,encoding='utf-8',newline='\n')
        if f.read_text(encoding='utf-8')!=text:
            raise ValueError(f.name)
        print(nm,'OK')

if __name__=='__main__':
    generate()
