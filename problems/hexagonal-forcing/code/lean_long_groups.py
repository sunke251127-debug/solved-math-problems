"""Assemble the three spectral families, including cross-family separation."""
import argparse
from lean_long_frames import combine
from lean_coverage8 import inclusion
from lean_catalogue8 import header, end_file, SAVED, FOLDER


def family(word, k, count, names):
    label='Line'+word
    out=header('SpanDivision','LongTurns',*names)
    out += ['open World','set_option maxHeartbeats 40000000',
            'set_option maxRecDepth 32000','',
            'def line'+word+' := '+' ++ '.join(n+'.family' for n in names),
            'def chars'+word+' := '+' ++ '.join(n+'.keys' for n in names),'',
            f'theorem book{word} : SpanBook {" ".join(word)} {k} {5452*2**k} {count} line{word} chars{word} := by',
            '  refine ⟨'+combine(names,'add','test')+',',
            '    ?_,'+combine(names,'add','volume')+',?_⟩',
            '  · simp only [chars'+word+',List.length_append,'+','.join(n+'.size' for n in names)+']']
    if word=='010':
        out+=['  apply cover_middle1 short_leg short_leg (by decide)']
        groups=[('4x0',[0,1]),('4x2',[2,3,4,-2])]
    else:
        first='next_leg' if word=='100' else 'short_leg'
        out+=[f'  apply cover_middle0 {first} short_leg (by decide)']
        groups=[('3x0',[0,1])]
    for tag,ids in groups:
        out += [f'  · apply pairs{tag}.use','    intro s h',
                f'    simp only [longSeats{tag},List.mem_cons,List.not_mem_nil,or_false] at h',
                '    rcases h with '+'|'.join(['rfl']*len(ids))]
        for idx in ids:
            fact=names[abs(idx)]+'.cover'+('.reversed' if idx<0 else '')
            out+=['    · exact '+fact+'.mono fun _ m => '+inclusion(abs(idx),len(names))]
    end_file(label,out+[''])


def main(write):
    family('000',11,651,['Span3002x3','Span3003x3'])
    family('100',12,3694,['Span3002x4','Span3003x4'])
    family('010',12,1898,['Span4002x3','Span4003x3','Span4202x3','Span4203x3','Span4212x3'])
    for n,s in SAVED.items():
        s=s.replace('lean_five.py','lean_long_groups.py')
        path=FOLDER/'twelve'/(n+'.lean')
        if write:
            path.write_text(s,encoding='utf8',newline='\n')
        assert path.read_text(encoding='utf8')==s,n
    print('Checked the three families of long branches.')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    main(parser.parse_args().write)
