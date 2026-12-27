"""Construct explicit, kernel-checked examples for the joint-spectrum study."""
import argparse
from lean_shapes import FOLDER,points
from lean_spectra import HEADER,END,instance
from lean_banks import witness_shape,opt_order
from joint_chain import cells,transfer,moments

WORDS = {'Split9':(1,1),'Split10':(1,2),'Split12':(0,1,0),
         'Split17A':(0,0,1,1),'Split17B':(0,1,0,1)}


def wide(values, readable):
    assert not readable and all(0 <= n < 512 for n in values)
    return hex(sum(v << (9*i) for i,v in enumerate(values)))


def render(label, word):
    S = witness_shape(cells(word))
    h = transfer(word)
    k = min(h)
    name = label[0].lower()+label[1:]
    if k < 17:
        body,v,n = instance(name,S,opt_order)
    else:
        body,v,n = instance(name,S,opt_order,pack=wide)
        body = body.replace('digit ', 'digit9 ').replace('pick ', 'pick9 ')
        body = body.replace('def encode', """def digit9 (n i : ℕ) : ℕ := (n >>> (9*i)) % 512
def pick9 (m n i : ℕ) : Fin (m+1) := ⟨digit9 n i % (m+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
def encode""")
    assert {i:y for i,y in enumerate(v) if y} == h
    print(label,len(S),sum(v),moments(h),n,v[k:],flush=True)
    top = HEADER.replace('import SmallData','import LineStats').replace(
        'lean_spectra.py','lean_split.py').replace('10000000','42000000').replace('12000','36000')
    return top+f'\ndef {name} : List Pt := {points(S)}\n'+body+f"""
theorem {name}_example : Example {name} {k} {sum(v)} {v[k]} :=
  example_of {name}_checked (by decide) rfl rfl rfl rfl

"""+END


def run():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    cfg = ap.parse_args()
    for k,w in WORDS.items():
        text = render(k,w)
        path = FOLDER/(k+'.lean')
        if cfg.write:
            path.write_text(text,encoding='utf-8',newline='\n')
        assert text == path.read_text(encoding='utf-8')


if __name__=='__main__':
    run()
