"""A reusable 35-cell arm opposite a 44-cell arm at order twelve.
All but one socket occur in the order-eleven boards. Their masks are
checked again for exactness before using them for upper bounds.
"""
from functools import cache
from lean_offset_centers import orders, base, check, save, info, seat, port, arr
from lean_offset_shelves import begin, cells, fixed
from lean_wide_caps import cap_name, bump, turn, longarms
from lean_wide_frames import plate


def emit(n, lines):
    save('lean_offset_short', n, lines)


def label(j,u):
    return f'PathWest{j}p{u}'


def newly():
    C, S = info(3)
    s = S[2]
    V = [a for a in C if a not in port(*s)]
    marks = []
    X = []
    I = []
    for i,L in enumerate(longarms()):
        U = turn(L,s)
        tag = bump(V,U)
        if not tag:
            tag = f'.save {len(X)}'
            X.append(U)
            I.append(i)
        marks.append(tag)
    return X, I, marks


@cache
def panes(j,u):
    return newly()[0] if (j,u)==(3,2) else plate(j,u)[1]


def make_new():
    H = base(3)
    s = info(3)[1][2]
    X,I,T = newly()
    n = label(3,2)
    out = begin('PinsChecked12', fixed(3), *[cap_name(3,i) for i in I])
    out += [f'namespace {n}', f'def site : Seat := {seat(s)}','']
    for i,Y in enumerate(X):
        out.append(f'def panel{i} : Panel := '+cells(Y,i))
    out += ['def panes := '+arr('panel'+str(i) for i in range(len(X))), '']
    v = 'DeepPins.nil site 4'
    for i,m in reversed(list(enumerate(I))):
        v = (f'pin_panel (s:=site) (X:=addWrow{m}) panel{i} ReachWx{m}.limb\n    '
             f'(by decide +kernel) (\n    {v})')
    out += ['theorem pins : DeepPins site 4 panes :=', '  '+v, '',
            f'theorem exact_block : allPanels {H} site 35 panes=true := by decide +kernel', '',
            f'theorem masks : MarksOnly panes := (allPanels_left exact_block pins).2', '',
            'def trace : List Mark := '+arr(T), '',
            f'theorem shelf : Saddle.Shelf {H} site panes := by',
            '  refine ⟨(allPanels_left exact_block pins).1,accepts_of trace ?_,?_,?_⟩',
            '  all_goals decide +kernel', '', 'end '+n]
    emit(n,out)


def main():
    for j in [0,1,3]:
        for u in sorted({u for u,t in orders(j)}):
            if (j,u)==(3,2):
                make_new()
                continue
            ref, X, _ = plate(j,u)
            n = label(j,u)
            H = base(j)
            assert all(-16<=x<32 and y>=-24 for Z in X for x,y in Z)
            out = begin('PinsChecked12',ref)
            out += [f'namespace {n}', f'abbrev site := {ref}.site', f'abbrev panes := {ref}.panes','',
                    'theorem masks : MarksOnly panes := by', '  apply for_left', '  decide +kernel','',
                    f'theorem shelf : Saddle.Shelf {H} site panes := by',
                    f'  refine ⟨{ref}.board,{ref}.screen,?_,?_⟩', '  all_goals decide +kernel', '',
                    'end '+n]
            emit(n,out)


if __name__ == '__main__':
    check(main)
