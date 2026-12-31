"""Regenerate the small bent ends and all ten-terminal ends at order nine."""
import argparse
from pathlib import Path
from nine_frames import (ten_bodies, stock, small_bodies, Posts, Hub, O, transform,
                          extend_rooms, bump, port, turn, wing)
from lean_wing_caps import (arr, seat, records, pose, header, tables, states, FOLDER)
from lean_menus import tag_list, port_list, layout


def put(name, out, write, *, core=False, script='lean_nine_ends'):
    text='\n'.join(out+['end Hex.Honey.Grow',''])
    text=text.replace('code/lean_five.py',f'code/{script}.py')
    path=(FOLDER if core else FOLDER/'twelve')/(name+'.lean')
    if write:
        path.write_text(text,encoding='utf8',newline='\n')
    if path.read_text(encoding='utf8')!=text:
        raise ValueError(name)


def start(*modules):
    return header(*modules)+['set_option maxHeartbeats 95000000','set_option maxRecDepth 32000','']


def ends(label, write):
    from lean_six_tips import all_bodies
    B={'P10':ten_bodies,'5':lambda:all_bodies(5),'V':lambda:[r[0] for r in small_bodies()]}[label]()
    Y,C=extend_rooms(B)
    assert Y==stock(label)
    out=start('TailCheck')
    if label=='5':
        out=start('TailCheck','Leaves5')
    else:
        out+=records(f'branch{label}',B)
    if label=='P10':
        put('TenBranches',out,write)
        modules=[]
        for t in range(5):
            M=f'TenRows{t}'
            modules.append(M)
            part=start('TailCheck')
            part+=records('addP10',Y)[200*t:200*(t+1)]
            part+=[f'def addP10part{t} : Stock := '+
                   arr(f'addP10row{i}' for i in range(200*t,200*(t+1))),'']
            put(M,part,write)
        out=start('TenBranches',*modules)
        out+=['def addP10 : Stock := '+'++'.join('addP10part'+str(i) for i in range(5)),'']
    else:
        out+=records(f'add{label}',Y)
    put('Tails'+label,out,write)
    if label=='P10':
        names=[]
        for j,entry in enumerate(C):
            name=f'TenReview{j}'
            names.append(name)
            if j in (4,5,6,8):
                # Large indexes require longer list lookups. Check blocks of
                # 33 and prove that the blocks give exactly the original row.
                rows=entry[1:-1].split(',')
                assert len(rows)==len(B)==198
                specs=[]
                for r in range(6):
                    sub=name+'x'+str(r)
                    specs.append(sub)
                    mark=f'P{j}x{r}'
                    interval=range(33*r,33*(r+1))
                    part=start('TailsP10')
                    part+=[f'def slice{mark} : Stock := '+arr(f'branchP10row{i}' for i in interval),
                           f'def moves{mark} : List Mark := '+arr(rows[i] for i in interval),'',
                           f"theorem verified{mark} : review (checkTail addP10 (bridges[{j}]'(by decide)))",
                           f'    slice{mark} moves{mark}=true := by decide +kernel','']
                    put(sub,part,write)
                part=start('ReviewAppend',*specs)
                def joined(tag):
                    return ' ++ '.join(tag+f'P{j}x{r}' for r in range(6))
                def args(tag):
                    return ' '.join(tag+f'P{j}x{r}' for r in range(6))
                part+=[f"def movesP{j} : List Mark := "+joined('moves'),'',
                       f"theorem verifiedP{j} : review (checkTail addP10 (bridges[{j}]'(by decide)))",
                       f'    branchP10 movesP{j}=true :=',
                       f"  review_six (checkTail addP10 (bridges[{j}]'(by decide))) branchP10",
                       '    '+args('slice'),'    '+args('moves')+' rfl','    '+args('verified'),'']
                put(name,part,write)
                continue
            part=start('TailsP10')
            part+=[f'def movesP{j} : List Mark := '+entry,'',
                   f'theorem verifiedP{j} : review (checkTail addP10 (bridges[{j}]\'(by decide)))',
                   f'    branchP10 movesP{j}=true := by decide +kernel','']
            put(name,part,write)
        out=start(*names)
        out+=['private theorem more {L : Link} {Ls : List Link} {B : List Mark} {Bs : List (List Mark)}',
              '    (a : review (checkTail addP10 L) branchP10 B=true)',
              '    (b : review (fun X => review (checkTail addP10 X) branchP10) Ls Bs=true) :',
              '    review (fun X => review (checkTail addP10 X) branchP10) (L::Ls) (B::Bs)=true :=',
              '  Bool.and_eq_true_iff.mpr ⟨a,b⟩','',
              'theorem addP10_checked : TailList branchP10 addP10 := by',
              '  refine tails_of_review (K:='+arr('movesP'+str(j) for j in range(len(C)))+') ?_']
        for j in range(len(C)):
            out+=[f'  refine more verifiedP{j} ?_']
        put('ReviewP10',out+['  rfl',''],write)
        return
    out=start('Tails'+label)
    out+=[f'def add{label}codes : List (List Mark) := [','  '+',\n  '.join(C)+']','',
          f'theorem add{label}_checked : TailList branch{label} add{label} :=',
          f'  tails_of_review (K:=add{label}codes) (by decide +kernel)','']
    put('Review'+label,out,write)


def spurs(write):
    from lean_six_tips import all_tails
    out=start('SpurFit','Tails2','TailsV')
    positions={(j,i,f):r for r,(_,j,i,f) in enumerate(small_bodies())}
    g,h=[pose((*Posts['A'],f)) for f in (False,True)]
    for j in 'BC':
        s=Posts[j]
        tests=[]
        for i,Z in enumerate(all_tails(2)):
            test=bump([p for p in Hub if p not in port(*s)],turn(Z,s))
            if not test:
                test=f'.keep {positions[j,i,False]} {positions[j,i,True]}'
            tests.append(test)
        out+=[f'theorem spurV{j} : SpurList branchV add2 post{j} :=',
              f'  spur_list {g} {h}',
              f'    {arr(tests)} (by decide +kernel)','']
    out+=['theorem spurV (s : Seat) (e : s=postB ∨ s=postC) : SpurList branchV add2 s := by',
          '  rcases e with rfl|rfl','  · exact spurVB','  exact spurVC','']
    put('SpursV',out,write)


def short_rows(C,n):
    P,order,_,_=tables(C)[2]
    rows=list(states(P))
    selected=set()
    for t in P.terminals:
        for a,b in rows:
            if a>>t&1!=(t in P.sources) and b>>t&1 and b.bit_count()<=n:
                selected.add((a,b))
                break
    return selected


def shuffle(rows,order):
    def mask(a):
        return sum(1<<j for j,t in enumerate(order) if a>>t&1)
    return sorted((mask(a),mask(b)) for a,b in rows)


def marked(j,write):
    C,P,geo=wing(5,j)
    title=f'fig5_{j}'
    name=f'TenMark{j}'
    m,_,ports,_,_=layout(C,title,5)
    tags=shuffle(short_rows(C,5),tables(C)[2][1])
    out=start('NinthLeaves','TailsP10',f'Bank5Group{j//10}')
    out+=['open Charge C'+title,'',f'namespace {name}',tag_list(tags),
          port_list(m,ports),'def sites : List Seat := '+arr(map(seat,P)), '',
          f'theorem identified : Identified {title} order mesh.block := by',
          '  apply identify mesh nextStep',
          geo.rsplit('  · decide +kernel\n',1)[0].rstrip(),'',
          'theorem limits : Pruned order 5 tags posts := by',
          '  refine ⟨?_,?_,?_⟩','  · unfold Matrix.legal','    decide +kernel',
          '  · decide +kernel','  · unfold sweep','    decide +kernel','',
          f'theorem placed : SeatsAt {title} mesh.block posts sites := by',
          '  unfold SeatsAt','  decide +kernel','',
          f'theorem faces : ∀ s ∈ sites, Posed branchP10 {title}.toFinset s.1 (Seat.cap s).toFinset := by',
          '  intro s hs']
    if P:
        out+=['  simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at hs',
              '  rcases hs with '+'|'.join(['rfl']*len(P))]
    else:
        out+=['  exact (List.not_mem_nil hs).elim']
    for p,d in P:
        body=set(C)-port(p,d)
        x,y=[ten_bodies().index(tuple(sorted(transform(body,p,d,O,0,f)))) for f in (False,True)]
        g,h=[pose((p,d,f)) for f in (False,True)]
        out+=[f'  · exact fits_two (s:={seat((p,d))}) (i:={x}) (j:={y})',
              f'      (L:=branchP10row{x}) (K:=branchP10row{y}) rfl rfl {g} {h}',
              '      (by decide +kernel) (by decide +kernel)']
    out+=['',f'theorem here : AtTen branchP10 {title} := ten_marked identified limits placed faces',
          '',f'end {name}','']
    put(name,out,write)


def full(write):
    out=start(*[f'TenMark{j}' for j in range(29)])
    out+=['theorem allTenMarks : OnStock (AtTen branchP10) tenList := by',
          '  rw [show tenList='+arr(f'fig5_{j}' for j in range(29))+' by decide +kernel]',
          '  exact '+'('.join([f'OnStock.cons TenMark{j}.here ' for j in range(29)]
                             +['OnStock.nil _'])+')'*29,'']
    put('TenMarked',out,write)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    a=ap.parse_args()
    for label in ('V','P10','5'):
        ends(label,a.write)
    spurs(a.write)
    for j in range(29):
        marked(j,a.write)
    full(a.write)
    print('Verified 77 generated modules for the two new end types')
