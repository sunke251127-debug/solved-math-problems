"""Bring all sixteen centre/pair cases together, with no appeal to
the previously published coordinate catalogue in the coverage proof.
"""
import argparse
from lean_long_frames import combine
from lean_wide_frames import options, glue
import csv
from collections import Counter
from lean_coverage8 import inclusion
from lean_catalogue8 import header, end_file, SAVED, FOLDER

def prove_distinct(start='bins',prefix='seg',width=6):
    L=[]
    def walk(b,level):
        if level==0:
            name=prefix+b
            L.extend([f'private theorem {name} : Buck.distinct 0 ({start}'+''.join('.'+a for a in b)+') := by',
                      '  apply Buck.finish 22','  decide +kernel',''])
            return name
        return '(Buck.fork '+walk(b+'1',level-1)+' '+walk(b+'2',level-1)+')'
    proof=walk('',width)
    L += [f'theorem unique : Buck.distinct {width} {start} :=', '  '+proof,'']
    return L


def key_parts(name, prefix, table, scope, levels, *, degree=22, begin=header,
              deliver=end_file):
    """Separate the kernel reductions. Every leaf still proves Nodup
    for its original bucket, and every split node is checked by Buck.fork."""
    from itertools import product
    assert 1 <= levels < 6
    setup = ['set_option maxRecDepth 50000','set_option maxHeartbeats 90000000','',
             'namespace '+scope,'']
    parts = []
    for addr in product('12', repeat=levels):
        bits = ''.join(addr)
        start = 'bins'+''.join('.'+p for p in addr)
        module = prefix+bits
        parts.append(module)
        out = begin(table) + setup
        for line in prove_distinct(start, 'seg'+bits, 6-levels):
            out.append(line.replace('finish 22','finish '+str(degree))
                       .replace('theorem unique','theorem unique'+bits))
        deliver(module, out+['end '+scope,''])

    def collect_parts(path=''):
        if len(path) == levels:
            return 'unique'+path
        return '(Buck.fork '+collect_parts(path+'1')+' '+collect_parts(path+'2')+')'
    out = begin(*parts) + setup
    out += ['theorem unique : Buck.distinct 6 bins :=', '  '+collect_parts(), '']
    deliver(name, out+['end '+scope,''])


def grids(j):
    return [f'Grid11c{j}p{u}{v}' for u,v in options(j)]


def collect():
    names=sum((grids(j) for j in range(4)),[])
    out=header(*names)
    out += ['set_option maxRecDepth 50000','set_option maxHeartbeats 65000000','',
            'namespace WideList',
            'def family := '+' ++ '.join(n+'.family' for n in names),
            'def keys := '+' ++ '.join(n+'.keys' for n in names),
            'def bins := '+glue(names),'',
            'theorem all_rows : LabelBook family keys bins 35561 :=',
            '  '+combine(names,'add','witness'),'']
    out += ['end WideList','']
    end_file('FullGrid',out)
    key_parts('FullKeys','Keys11p','FullGrid','WideList',4)


def cover():
    names=sum((grids(j) for j in range(4)),[])
    out=header('CaseCover','FullKeys','ClassCount')
    out+=['open World','set_option maxRecDepth 50000','set_option maxHeartbeats 72000000','',
          'theorem wide_coverage (A : Finset Pt) (a : Optimal A 11) : Within WideList.family A := by',
          '  refine cover_wide ?_ ?_ ?_ ?_ a']
    for j in range(4):
        group=grids(j)
        out += [f'  · apply widePairs{j}.use','    intro s h']
        if not group:
            out+=['    simp [wideSeats2] at h']
            continue
        out += [f'    simp only [wideSeats{j},List.mem_cons,List.not_mem_nil,or_false] at h',
                '    rcases h with '+'|'.join(['rfl']*len(group))]
        for name in group:
            out += [f'    · exact {name}.cover.mono fun _ m => '+inclusion(names.index(name),len(names))]
    out+=['','theorem complete11 : Catalogue WideList.family 11 35561 :=',
          '  WideList.all_rows.complete WideList.unique wide_coverage','',
          'theorem N_eleven : N 11=35561 := complete11.number','']
    with (FOLDER.parent/'data'/'wide_join.csv').open(encoding='utf8',newline='') as stream:
        counts=Counter((int(r['center']),int(r['first_slot']),int(r['second_slot']))
                       for r in csv.DictReader(stream))
    label=[]
    for j in range(4):
        for u,v in options(j):
            caption=f'class11c{j}p{u}{v}'
            label.append(caption)
            group=f'Grid11c{j}p{u}{v}'
            out+=[f'def {caption} : CenterCase :=',
                  f'  ⟨best3_{j},Plate11c{j}p{u}.site,Plate11c{j}p{v}.site,',
                  f'    {group}.family,{group}.keys,{counts[j,u,v]}⟩','',
                  f'theorem {caption}_ok : {caption}.Test :=',
                  f'  CenterCase.of_book {group}.witness {group}.cover','']
    out+=['def cases11 : List CenterCase := ['+',\n    '.join(label)+']','',
          'theorem case_table11 : CaseTable cases11 := by',
          '  constructor','  · intro r m',
          '    simp only [cases11,List.mem_cons,List.not_mem_nil,or_false] at m',
          '    rcases m with '+'|'.join(['rfl']*len(names))]
    out+=['    · exact '+z+'_ok' for z in label]
    out+=['  · have p := Buck.check WideList.all_rows.route WideList.unique',
          '    change ('+' ++ '.join(n+'.keys' for n in names)+').Nodup at p',
          '    simp only [List.append_assoc] at p',
          '    simp only [cases11,List.flatMap_cons,List.flatMap_nil,List.append_nil]',
          '    exact p',
          '  intro D a','  refine D.case_cover ?_ ?_ ?_ ?_ a']
    for j in range(4):
        group=grids(j)
        out+=['  · intro q m']
        if not group:
            out+=['    simp [wideSeats2] at m']
            continue
        out+=[f'    simp only [wideSeats{j},List.mem_cons,List.not_mem_nil,or_false] at m',
              '    rcases m with '+'|'.join(['rfl']*len(group))]
        for name in group:
            i=names.index(name)
            bit='List.mem_cons.mpr (.inr ('*i+'List.mem_cons_self'+'))'*i
            out+=['    · exact ⟨'+label[i]+','+bit+',rfl,rfl,rfl⟩']
    out+=['','theorem central_case11 (D : World) (a : Optimal D.A 11) :',
          '    ∃! r, r ∈ cases11 ∧ D.Recognizes r := case_table11.unique D a','',
          'theorem central_iff11 (D : World) (a : Optimal D.A 11) (r : CenterCase) (h : r ∈ cases11) :',
          '    D.Recognizes r ↔ Within r.shapes D.A := case_table11.recover h D a','',
          'theorem central_counts11 (r : CenterCase) (h : r ∈ cases11) :',
          '    ∃ f : Fin r.count → Finset Pt, Represents r.Family f := case_table11.counted h','',
          'theorem central_numbers11 : cases11.map CenterCase.count=',
          '    ['+','.join(str(counts[j,u,v]) for j in range(4) for u,v in options(j))+'] := rfl','']
    end_file('WideResult',out)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    write=parser.parse_args().write
    collect()
    cover()
    for n,s in SAVED.items():
        s=s.replace('lean_five.py','lean_wide_groups.py')
        path=FOLDER/'twelve'/(n+'.lean')
        if write:
            path.write_text(s,encoding='utf8',newline='\n')
        assert path.read_text(encoding='utf8')==s,n
    print('All area-minimizing grids at order eleven.')
