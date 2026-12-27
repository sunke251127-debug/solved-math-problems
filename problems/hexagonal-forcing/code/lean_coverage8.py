"""Rebuild the five two-port reductions and assemble the full catalogue for k=8."""
import argparse
from lean_catalogue8 import (frames, header, end_file, stem, base, centers_list, pose,
                             bump, port, turn, sets, transforms, tables, arr, seat,
                             FOLDER, SAVED)


def packet(j):
    return [r for r in frames() if r[1]==j]


def geometry(j):
    tag=stem(j)
    name='Picks'+tag
    A=base(j)
    coords={}
    c=packet(j)[0][2]
    empty={}
    bad=[]
    for r,_,s,t,i,b,X,Y,n in centers_list():
        if r!=j:
            continue
        coords.update({i:s,b:t})
        if n==2 and (not X or not Y):
            if not X:
                empty[i]=s
                bad.append((s,t,'L',i))
            else:
                empty[b]=t
                bad.append((s,t,'R',b))
    size=len(tables(c)[2][1])
    sites=[coords.get(i,((0,0),0)) for i in range(size)]
    pairs=[(s,t) for _,_,_,s,t,*_ in packet(j)]+[(s,t) for s,t,_,_ in bad]
    out=header('TwoMarks','Vault'+tag)+['open Charge',f'namespace {name}',
        'open C'+A+' Mid3'+tag,'',
        f'def pick (x : Fin {size}) : Seat :=',
        '  ('+arr(map(seat,sites))+' : List Seat)[x.val]?.getD ((0,0),0)','',
        'def pairs : List (Seat × Seat) := '+arr('('+seat(s)+','+seat(t)+')' for s,t in pairs),
        'def poses : List Pose := '+arr(map(pose,transforms(c,set(c)))),'',
        f'theorem identity_code : Identified {A} order mesh.block :=',
        f'  Vault{tag}.geometry.identify (by decide) (by unfold Layout.Correct;decide +kernel)','',
        f'theorem site : ∀ w ∈ posts, SeatsAt {A} mesh.block [w] [pick w.1] := by',
        '  unfold SeatsAt','  decide +kernel','',
        f'theorem paired : PairScreen {A} tags posts pick pairs poses := by',
        '  unfold PairScreen PairPositions FreePair','  decide +kernel','']
    for i,s in empty.items():
        marks=[bump([v for v in c if v not in port(*s)],turn(u,s)) for u in sets()[6]]
        assert all(marks)
        out += [f'def blocked{i} : List Mark := '+arr(marks),
                f'theorem denied{i} : Accepts {A} {seat(s)} add6 [] :=',
                f'  accepts_of blocked{i} (by decide +kernel)','']
    end_file(name,out+['end '+name,''])
    return bad


def inclusion(i,n):
    expr='m'
    if i>0:
        expr='(List.mem_append.mpr (.inr m))'
    for _ in range(n-i-1):
        expr='(List.mem_append.mpr (.inl '+expr+'))'
    return expr


def group(j):
    tag=stem(j)
    name='Group8'+tag
    A=base(j)
    ids=[num for num,*_ in packet(j)]
    bad=[] if j<0 else geometry(j)
    out=header(*(['Picks'+tag] if j>=0 else []),*['Pairing'+str(i) for i in ids])
    out += [f'def oct{tag} : Stock := '+' ++ '.join('Pairing'+str(i)+'.family' for i in ids),'']
    if j<0:
        out+=['theorem octH_joins (p : Seat) (h : p=postB ∨ p=postC) :',
              '    JoinsAt octH hubCells postA p addP8 add6 := by',
              '  rcases h with rfl|rfl']
    else:
        out+=[f'theorem oct{tag}_joins : ∀ p ∈ Picks{tag}.pairs, JoinsAt oct{tag} {A} p.1 p.2 add6 add6 := by',
              '  intro p h',f'  simp only [Picks{tag}.pairs,List.mem_cons,List.not_mem_nil,or_false] at h',
              '  rcases h with '+'|'.join(['rfl']*(len(ids)+len(bad)))]
    for i,num in enumerate(ids):
        out+=[f'  · exact Pairing{num}.cover.mono fun _ m => '+inclusion(i,len(ids))]
    for _,_,side,i in bad:
        out+=[f'  · exact JoinsAt.dead{side} Picks{tag}.denied{i}']
    end_file(name,out+[''])


def totals():
    out=header(*['Group8'+stem(i) for i in range(-1,5)])
    out+=['def octMiddle : Stock := octA ++ octB ++ octC ++ octD ++ octE',
          'def octAll : Stock := octH ++ octMiddle','']
    for j in range(5):
        tag=stem(j)
        out += [f'theorem oct{tag}_in {{A : Finset Pt}} (e : Within oct{tag} A) : Within octMiddle A := by',
                '  obtain ⟨B,m,y⟩ := e',f'  exact ⟨B,{inclusion(j,5)},y⟩','']
    end_file('Group8',out)
    out=header('Group8','KeySplit',*['Prints'+str(i) for i in range(22)])
    def bundle(tag,fs,ks,ts):
        expr=ts[0]
        for v in ts[1:]:
            expr=f'({expr}.add {v})'
        out.extend([f'def keys8{tag} : List ℤ := '+' ++ '.join(ks),'',
                    f'theorem oct{tag}_valid : IdentifiesList {fs} keys8{tag} 8 :=',
                    '  '+expr,''])
    for j in range(-1,5):
        tags=['Prints'+str(num) for num,*_ in packet(j)]
        bundle(stem(j),'oct'+stem(j),[s+'.keys' for s in tags],[s+'.test' for s in tags])
    for tag,items in [('Middle',list('ABCDE')),('All',['H','Middle'])]:
        bundle(tag,'oct'+tag,['keys8'+s for s in items],['oct'+s+'_valid' for s in items])
    out+=['theorem oct_different : keys8All.Nodup := by',
          '  apply sparse_keys 22','  decide +kernel','',
          'theorem oct_counts : keys8H.length=1188 ∧ keys8A.length=167 ∧ keys8B.length=71 ∧',
          '    keys8C.length=323 ∧ keys8D.length=20 ∧ keys8E.length=332 ∧',
          '    keys8Middle.length=913 ∧ keys8All.length=2101 := by decide +kernel','']
    end_file('OctKeys',out)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    args=ap.parse_args()
    for j in range(-1,5):
        group(j)
    totals()
    for name,s in SAVED.items():
        s=s.replace('lean_five.py','lean_coverage8.py')
        path=FOLDER/(name+'.lean')
        if args.write:
            path.write_text(s,encoding='utf-8',newline='\n')
        if path.read_text(encoding='utf-8')!=s:
            raise ValueError(name)
    print('Verified',len(SAVED),'files')


if __name__=='__main__':
    main()
