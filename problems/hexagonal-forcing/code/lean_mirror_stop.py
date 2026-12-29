"""Check the mirror-axis obstruction at the 22-cell central patch.

Generate local lists from clear contact pairs without requiring the
neighbouring patch to be a leaf. All filters include Lean witnesses.
"""
import argparse
from lean_nine_ends import put as put_generated, start, arr, seat, records, pose
from nine_frames import Hub,port,bump,transform,O,extend_rooms,centres,turn


def places(C):
    return [(p,d) for p in sorted(C) for d in range(6) if port(p,d)<=set(C)
            and not bump(set(C)-port(p,d)-{p},port(p,d))]


def beams():
    return sorted({tuple(sorted(transform(set(C)-port(p,d),p,d,O,0,f)))
      for C in [Hub]+list(centres(6)) for p,d in places(C) for f in (False,True)})


def put(name,out,write):
    put_generated(name,out,write,script='lean_mirror_stop')


def stocks(B,write):
    out=start('ClearSeats','MatchScreen','HubShapes')
    out+=records('branchRay',B)
    put('RayBodies',out,write)
    names=['hubCells','best3_0','best3_1','best3_2','best3_3','other3_0']
    for i,C in enumerate([Hub]+list(centres(6))):
        w=names[i]
        L=places(C)
        out=start('RayBodies')
        out+=[f'def raySeats{i} : List Seat := '+arr(map(seat,L)),'',
              f'theorem roster{i} : SeatRoster {w} raySeats{i} := by',
              '  unfold SeatRoster ClearAt','  decide +kernel','',
              f'theorem rayPoses{i} : ∀ s ∈ raySeats{i},',
              f'    Posed branchRay {w}.toFinset s.1 (Seat.cap s).toFinset := by',
              '  intro s m',f'  simp only [raySeats{i},List.mem_cons,List.not_mem_nil,or_false] at m',
              '  rcases m with '+'|'.join(['rfl']*len(L))]
        for p,d in L:
            body=set(C)-port(p,d)
            a,b=[B.index(tuple(sorted(transform(body,p,d,O,0,f)))) for f in (False,True)]
            g=pose((p,d,False))
            h=pose((p,d,True))
            out+=[f'  · exact fits_two (s:={seat((p,d))}) (i:={a}) (j:={b})',
                  f'      (L:=branchRayrow{a}) (K:=branchRayrow{b}) rfl rfl {g} {h}',
                  '      (by decide +kernel) (by decide +kernel)']
        put('RaySeats'+str(i),out+[''],write)


def wings(B,write):
    Y,C=extend_rooms(B)
    assert len(Y)==142 and len(B)==25
    out=start('RayBodies')
    out+=records('addRay',Y)
    out+=['def rayCodes : List (List Mark) := [','  '+',\n  '.join(C)+']','',
          'theorem addRay_checked : TailList branchRay addRay :=',
          '  tails_of_review (K:=rayCodes) (by decide +kernel)','']
    put('RayWings',out,write)
    return Y


def crosses(Y,write):
    A=list(centres(6))[3]
    L=places(A)
    assert len(L)==6
    for i,s in enumerate(L):
        marks=[]
        clean=0
        body=[p for p in A if p not in port(*s)]
        for Z in Y:
            X=turn(Z,s)
            mark=bump(body,X)
            if mark is None:
                clean+=1
                n=next(j for j,(x,y) in enumerate(X) if x==5 or y==5 or x+y==10)
                mark=f'.save {n}'
            marks.append(mark)
        assert clean==14
        out=start('RayCheck','RayWings')
        out+=[f'def crossing{i} : List Mark := '+arr(marks),'',
              f'theorem obstruction{i} : RayBlock best3_3 (5,5) {seat(s)} addRay :=',
              f'  rayBlock_of_review (K:=crossing{i}) (by decide +kernel)','']
        put('RayStop'+str(i),out,write)
    out=start('RaySeats4',*[f'RayStop{i}' for i in range(6)])
    out+=['theorem all_obstructions : ∀ s ∈ raySeats4, RayBlock best3_3 (5,5) s addRay := by',
          '  intro s m','  simp only [raySeats4,List.mem_cons,List.not_mem_nil,or_false] at m',
          '  rcases m with '+'|'.join(['rfl']*6)]
    out+=[f'  · exact obstruction{i}' for i in range(6)]
    put('RayStops',out+[''],write)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    write=ap.parse_args().write
    B=beams()
    stocks(B,write)
    crosses(wings(B,write),write)
    print('Checked 25 oriented bodies, 142 wings, 6 central ports and 84 axis hits')
