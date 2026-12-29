"""Check the ten possible four-cell connectors exactly once."""
from lean_centre12 import save, check, header, points
from lean_wide_caps import shelling, tables, mesh_body
from lean_join import rooms


def room(i, T):
    U = shelling({(x+4, y+4) for x, y in T})
    L = [(x-4, y-4) for x, y in U]
    (h, n, m, d, width), fields, _ = tables(U)
    assert (h, m, d) == (4, 1, 0)
    # One tautological loop supplies an inhabited arc type to the quotient.
    fields.update({k: '0' for k in ('fromE', 'toE', 'face', 'side')})
    name = 'UnitLink'+str(i)
    s = mesh_body(name, (h, n, 1, 1, width), fields, (4, 4)).split('def bitsAt')[0]
    return s+f"""def cells : List Pt := {points(L)}

theorem valid : SoundRoom bridges[{i}] := by
  constructor
  · apply mesh.single (L:=cells) (by decide)
    · unfold Layout.lists; decide +kernel
    · unfold Layout.Correct; decide +kernel
    · constructor
      · unfold Mesh.Verified; decide +kernel
      · unfold QuotientData.Paths; decide +kernel
      · unfold QuotientData.Project; decide +kernel
      · unfold QuotientData.Exact; decide +kernel
    decide +kernel
  all_goals decide +kernel

end {name}
"""


def main():
    data = rooms()
    assert len(data) == 10
    for i, (T, _) in enumerate(data):
        out = header('BodyRoom')+[room(i, T)]
        save('lean_unit_rooms', 'UnitLink'+str(i), out)
    out = header(*['UnitLink'+str(i) for i in range(10)])
    out += ['theorem all_unit_links : ∀ T ∈ bridges, SoundRoom T := by',
            '  intro T z', '  simp only [bridges,List.mem_cons,List.not_mem_nil,or_false] at z',
            '  rcases z with '+'|'.join(['rfl']*10)]
    out += [f'  · exact UnitLink{i}.valid' for i in range(10)]
    save('lean_unit_rooms', 'UnitLinks', out)


if __name__ == '__main__':
    check(main)
