"""Two local pin bounds and three solid sockets for each retained fork."""
from lean_fork_tables import grid, tile, options, rawports, tables
from lean_centre12 import save, check, header, seat, nodes, opt_order, row


def fee(j, r):
    return f'ForkFee{j}p'+''.join(map(str, r))


def fees(j, r):
    C, S = grid(j)
    m = tables(C)[0][2]
    view = tables(C)[2]
    i, h, k = [rawports(j)[v][1] for v in r]
    s, t, u = [seat(S[v]) for v in r]
    H = tile(j)
    n = fee(j, r)
    full = (1 << m)-1
    omit = full ^ (1 << i | 1 << h | 1 << k)
    out = header('ForkBooked', 'WideCenter'+str(j))
    out += ['set_option maxHeartbeats 35000000', 'set_option maxRecDepth 18000',
            f'namespace {n}', f'open Charge C{H} WideCenter{j}', '']
    for title, a, d in [('low', full, 1), ('high', full ^ (1 << i), 2)]:
        bins, rs = nodes(*view, start=(a, omit), choose_order=opt_order)
        assert not any(bins[:d])
        out += [f'def {title} : List (Row {m}) := [\n  '+',\n  '.join(map(row, rs))+']', '']
    out += [f'theorem price : ForkPriceCore {H}.toFinset (Seat.cap {s}).toFinset',
            f'    (Seat.cap {t}).toFinset (Seat.cap {u}).toFinset',
            f'    (tint ({s} : Seat).2) (tint ({t} : Seat).2) (tint ({u} : Seat).2) := by',
            f'  refine geometry.fork_cost (s:={s}) (t:={t}) (u:={u})',
            f'    socket{i} socket{h} socket{k} ?_ ?_ ?_ ?_ ?_ ?_ low high ?_ ?_ ?_ ?_ ?_']
    out += ['  · unfold simple;decide +kernel']*3+['  all_goals decide +kernel', '']
    for a, v, w in [('first', s, i), ('second', t, h), ('third', u, k)]:
        out += [f'theorem {a} : SolidOn {H}.toFinset (Seat.cap {v}).toFinset :=',
                f'  geometry.solid_on socket{w}', '']
    save('lean_fork_fees', n, out+['end '+n])


def main():
    for j in (0, 1, 3):
        for r in options(j):
            fees(j, r)


if __name__ == '__main__':
    check(main)
