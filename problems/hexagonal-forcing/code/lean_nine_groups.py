"""Join the eight frame lists and prove the global uniqueness checks."""
import argparse
import csv
from lean_nine_frames import (DATA,TAGS,COUNTS,FORMS,label,start,center,center_name,glue,combine,
                              tail_module)
from lean_nine_ends import put
from lean_coverage8 import inclusion
from lean_wide_groups import key_parts


def emit(name,out,write):
    put(name,out,write,core=False,script='lean_nine_groups')


def collect(out,name,mods,stats):
    n,m,h=stats
    out += [f'namespace {name}','']
    if mods:
        out+=['def family := '+' ++ '.join(q+'.family' for q in mods),
              'def keys := '+' ++ '.join(q+'.keys' for q in mods),
              'def bins := '+glue(mods),'',
              f'theorem witness : QBook family 9 keys bins {n} {m} {h} :=',
              '  '+combine(mods,'add','witness'),'']
    else:
        assert not (n or m or h)
        out+=['def family : Stock := []','def keys : List ℤ := []',
              'def bins := Buck.split 25 6 keys','',
              'theorem witness : QBook family 9 keys bins 0 0 0 := QBook.empty_book 9','']


def summary(rows):
    return [sum(int(r[k]) for r in rows) for k in ('classes','mirrors','halves')]


def mid(tag,j,rows,write):
    name=f'Ring9{tag}{j}'
    q,x,y,n,w=FORMS[tag]
    H=center(tag,j)
    base=center_name(tag,j)
    names=[label(tag,j,int(r['first_site']),int(r['second_site'])) for r in rows]
    live=[a for a,r in zip(names,rows) if int(r['reachable'])]
    out=start('QuarticCode','NinthRoute',base,tail_module(x),tail_module(y),*names)
    collect(out,name,live,summary(rows))
    out += [f'theorem cover : Leads add{x} add{y} family {n} {w} {H} := by',
            f'  apply {base}.cover '+('(fun _ => rfl)' if x==y else '(by intro h;contradiction)'),
            '  intro s h']
    if not rows:
        out += [f'  simp [{base}.choices] at h']
    else:
        out+=[f'  simp only [{base}.choices,List.mem_cons,List.not_mem_nil,or_false] at h',
              '  rcases h with '+'|'.join(['rfl']*len(names))]
        for m in names:
            if m in live:
                out+=[f'  · exact {m}.cover.mono fun _ m => '+inclusion(live.index(m),len(live))]
            else:
                out+=[f'  · exact {m}.cover family']
    emit(name,out+['','end '+name,''],write)
    return name


def group(tag,rows,write):
    name='Band9'+tag
    if tag=='TR':
        mods=[label(tag,i,0,1) for i in range(1,5)]
    else:
        q,x,y,n,w=FORMS[tag]
        if q==4:
            mods=[label(tag,0,0,1),label(tag,0,0,2)]
        else:
            mods=[mid(tag,j,[r for r in rows if int(r['centre'])==j],write)
                  for j in range({5:3,6:5,8:20}[q])]
    out=start(*mods)
    collect(out,name,mods,summary(rows))
    if tag=='TR':
        pass
    elif q==4:
        out+=[f'theorem cover (p : Seat) (h : p=postB ∨ p=postC) :',
              f'    JoinsAt family hubCells postA p add{x} add{y} := by',
              '  rcases h with rfl|rfl']
        for i,m in enumerate(mods):
            out+=[f'  · exact {m}.cover.mono fun _ m => '+inclusion(i,len(mods))]
        out+=['']
    else:
        bank='matchList' if q==6 else f'grid{q}'
        out+=[f'theorem cover : OnStock (Leads add{x} add{y} family {n} {w}) {bank} := by']
        if q==6:
            out+=['  rw [show matchList=[best3_0,best3_1,best3_2,best3_3,other3_0] by decide +kernel]']
        else:
            out+=[f'  unfold {bank}']
        for i,m in enumerate(mods):
            out+=['  refine OnStock.cons ('+m+'.cover.mono (U:=family) (fun _ m => '+
                  inclusion(i,len(mods))+')) ?_']
        out+=['  exact OnStock.nil _','']
    emit(name,out+[f'end {name}',''],write)
    return name


def global_table(mods,write):
    out=start(*mods)
    collect(out,'NineBook',mods,(82017,154,156))
    emit('NineCollection',out+['end NineBook',''],write)
    key_parts('NineKeys','Test9p','NineCollection','NineBook',5,
              degree=25,begin=start,deliver=lambda n,out:emit(n,out,write))


def coverage(mods,write):
    out=start('NineCollection','NinthRecovery','TenMarked','ReviewP10','NonaResult')
    out += ['namespace NineBook','',
            'theorem coverage (A : Finset Pt) (a : Optimal A 9) : Within family A := by',
            '  refine cover_nine allTenMarks addP10_checked ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a']
    for i,m in enumerate(mods[:-1]):
        f='extend_hub' if i<2 else 'extend_leads'
        out+=[f'  · exact {f} {m}.cover (fun _ m => '+inclusion(i,len(mods))+')']
    out+=['  intro B p t','  obtain ⟨X,m,e⟩ := PivotList.coverage B p t',
          '  exact ⟨X,List.mem_append.mpr (.inr (show X ∈ Band9TR.family from m)),e⟩','',
          'end NineBook','']
    emit('NineCoverage',out,write)


def generate(write):
    with (DATA/'nine_frames.csv').open(encoding='ascii') as f:
        rows=list(csv.DictReader(f))
    assert summary(rows)==[82017,154,156]
    mods=[]
    for tag in TAGS:
        active=[r for r in rows if r['family']==tag]
        assert summary(active)[0]==COUNTS[tag]
        mods.append(group(tag,active,write))
    global_table(mods,write)
    coverage(mods,write)
    print('Nine tables',len(rows),'frames',summary(rows))


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    generate(ap.parse_args().write)
