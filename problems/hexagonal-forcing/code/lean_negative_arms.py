"""A 20-cell branch and a 55-cell branch for a negative incidence at k=10.

Construct the long branch by screening the two opposite-colour sites
of a hub. Check conditional pin counts before any global placements.
"""
import argparse
from functools import cache
from lean_pivots import (geometry, header, end_file, SAVED, FOLDER, OPTIONS,
                         nodes, opt_order, row)
from lean_wide_caps import (Hub, Posts, O, front, transform, ends, records, turn, bump,
                            port, pose, arr, points)
from lean_join import bodies
from lattice import walk

A,B,C = [Posts[x] for x in 'ABC']


def screen(side):
    rem = [p for p in Hub if p not in port(*side)]
    return [(i,turn(x,side)) for i,x in enumerate(ends()) if not bump(rem,turn(x,side))]


@cache
def doubles():
    keep = []
    for a,u in screen(B):
        for b,v in screen(C):
            if bump(u,v):
                continue
            for flip in (False, True):
                t=tuple(sorted(transform((set(Hub+u+v)-port(*A)),*A,O,0,flip)))
                assert len(t)==55
                keep.append((t,a,b,flip))
    assert len(keep)==len({r[0] for r in keep})==96
    return keep


@cache
def sides(long):
    if long:
        return [list(x) for x,*_ in doubles()]
    return bodies(6)


def names(long):
    return ('branchY','Fee10y') if long else ('branch6','Fee10x')


def forks():
    out=header('DuoTurn')
    out+=records('branchY',sides(True))
    end_file('ForksY',out)
    out=header('ForksY')+OPTIONS+['namespace Doubles','']
    for label in 'BC':
        s=Posts[label]
        rem=[p for p in Hub if p not in port(*s)]
        data=screen(s)
        assert len(data)==13
        panes=[f'⟨{points(x)},{j},0,0⟩' for j,(i,x) in enumerate(data)]
        loc={i:j for j,(i,x) in enumerate(data)}
        trace=[bump(rem,turn(x,s)) or f'.save {loc[i]}' for i,x in enumerate(ends())]
        out+=[f'def pane{label}{i} : Panel := {r}' for i,r in enumerate(panes)]
        out+=['',f'def side{label} : List Panel := '+arr(f'pane{label}{j}' for j in range(13)),'',
              f'theorem ok{label} : Accepts hubCells post{label} add6 side{label} :=',
              f'  accepts_of {arr(trace)} (by decide +kernel)','']
    out+=['end Doubles','']
    end_file('ScreensY',out)
    positions={(x,y,f):i for i,(_,x,y,f) in enumerate(doubles())}
    g,h=[pose((*A,f)) for f in (False,True)]
    deps=[]
    for i,(a,u) in enumerate(screen(B)):
        name=f'ForkRowY{i}'
        deps.append(name)
        trace=[bump(u,v) or f'.keep {positions[a,b,False]} {positions[a,b,True]}'
               for b,v in screen(C)]
        out=header('ScreensY')+OPTIONS
        out+=['namespace Doubles','',
              f'theorem cover{i} : ForkRow branchY paneB{i} sideC :=',
              f'  fork_row {g} {h} {arr(trace)} (by decide +kernel)','',
              'end Doubles','']
        end_file(name,out)
    out=header(*deps)+OPTIONS
    out+=['namespace Doubles','',
          'theorem menu : ForkMenu branchY := by',
          '  refine ⟨sideB,sideC,okB,okC,?_⟩',
          '  intro x m',
          '  simp only [sideB,List.mem_cons,List.not_mem_nil,or_false] at m',
          '  rcases m with '+'|'.join(['rfl']*13)]
    out += [f'  · exact cover{i}' for i in range(13)]
    out += ['','end Doubles','']
    end_file('DoubleMenu',out)


def marker(j,view,sx,sy,ref):
    P,order,_,down=view
    *_,f=doubles()[j]
    def place(p):
        q,=transform([p],*A,O,0,f)
        return q
    def shifted(p):
        x,y=place(p)
        return x+sx,y+sy
    lines=[]
    for label,s in [('B',B),('C',C)]:
        v=next(iter(walk(shifted(next(iter(port(*s)))))))
        i=P.block[v]
        assert i in P.terminals
        ii=order.index(i)
        assert len(P.inter[i])==4 and not down[ii]
        L=sorted((x-sx,y-sy) for x,y in P.inter[i])
        lines+=[f'def rim{label} : List Pt := {points(L)}','',
                f'private theorem signal{label} : SideEnd mesh.patch rim{label}.toFinset false := by',
                f'  apply data_ok.side (i:={ii})',
                '  · decide +kernel','  · decide +kernel',
                '  · unfold QuotientData.Hits','    decide +kernel',
                '  · unfold simple','    decide +kernel','']
    coords=[(0,0),A[0],B[0],C[0]]
    assert all(len({P.block[v] for v in walk(shifted(p))})>1 for p in coords)
    pts=' '.join(str(place(p)).replace(' ','') for p in coords)
    lines+=[f'theorem signs : MarkedLimb basePair.toFinset {ref}.toFinset false := by',
            '  refine data_ok.marked ?_ signalB signalC ?_ ?_ ?_',
            f'    {pts} ?_ ?_ ?_ ?_']
    lines+=['  · decide +kernel']*4
    lines+=['  · unfold QuotientData.SplitCell','    decide +kernel']
    lines+=['  · unfold QuotientData.SpokeTest QuotientData.SplitCell','    decide +kernel']*3
    return '\n'.join(lines)+'\n'


def cost(long,j):
    branch,code=names(long)
    ref=f'{branch}row{j}'
    name=code+str(j)
    X=sides(long)[j]
    text,view,sx,sy=geometry(name,set(X)|front)
    P,order,up,down=view
    m=P.n
    a,=[i for i in P.terminals if {(x+sx,y+sy) for x,y in front}==P.inter[i]]
    i=order.index(a)
    assert not up[i] and len(P.blocks[a])==10
    hi=((1<<m)-1)^(1<<i)
    lo=hi & ~down[i]
    k,l=(6,7) if long else (3,2)
    for field,b,n in [('offTable',lo,l),('onTable',hi,k)]:
        F,U=nodes(*view,start=(b,b),choose_order=opt_order)
        assert not any(F[:n]) and F[n]
        text+=f'def {field} : List (Row {m}) := [\n  '+',\n  '.join(map(row,U))+']\n\n'
    text+=f"""theorem limb : PricedArm basePair.toFinset {ref}.toFinset true {k} {l} := by
  refine data_ok.priced_arm (i:={i}) (a:={lo}) ?_ ?_ ?_ ?_ offTable onTable ?_ ?_ ?_ ?_
  · decide +kernel
  · unfold QuotientData.Hits
    decide +kernel
  · unfold simple
    decide +kernel
  · unfold Matrix.rel Matrix.strict
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

"""
    if long:
        text+=marker(j,view,sx,sy,ref)+'\n'
    text+=f'end {name}\n'
    out=header('DuoCheck',*(['DuoWitness','ForksY'] if long else ['Leaves6']))
    end_file(name,out+OPTIONS+[text])


def combined():
    out=header(*(stem+str(i) for long in [False,True]
                 for stem in [names(long)[1]] for i in range(len(sides(long)))))+OPTIONS
    for long in [False,True]:
        branch,stem=names(long)
        n=len(sides(long))
        label='long' if long else 'short'
        start='theorem all_'+label+'_costs {X : List Pt} (m : X ∈ '+branch+') :'
        end=('    PricedArm basePair.toFinset X.toFinset true 6 7 ∧ '
             'MarkedLimb basePair.toFinset X.toFinset false := by' if long else
             '    PricedArm basePair.toFinset X.toFinset true 3 2 := by')
        out += [start,end,
                f'  simp only [{branch},List.mem_cons,List.not_mem_nil,or_false] at m',
                '  rcases m with '+' | '.join(['rfl']*n)]
        for i in range(n):
            x=stem+str(i)
            out.append('  · exact '+(f'⟨{x}.limb,{x}.signs⟩' if long else x+'.limb'))
        out+=['']
    end_file('AllCostsTen',out)


def generate(write):
    forks()
    for long in [False,True]:
        for i in range(len(sides(long))):
            cost(long,i)
    combined()
    for n,s in SAVED.items():
        s=s.replace('lean_five.py','lean_negative_arms.py')
        path=FOLDER/'twelve'/(n+'.lean')
        if write:
            path.write_text(s,encoding='utf8',newline='\n')
        assert path.read_text(encoding='utf8')==s,n
    print(len(SAVED),'modules, 10 short arms, 96 long arms, 13 x 13 hub placements')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    generate(parser.parse_args().write)
