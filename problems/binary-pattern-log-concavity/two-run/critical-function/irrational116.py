"""Finite-field separation from rational coordinates for the 116 branch."""
import edge_modular as e
if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    e.K=116;e.P=563
    assert all(e.P%i for i in range(2,24))
    e.setup()
    assert all(len(g)==25 and all(a[-1] for a in g) for g in e.rows)
    assert len(e.A)==59 and len(e.R)==118 and len(e.S)==117
    assert e.special()==[0]*8
    assert not e.horizontal()
    assert not e.vertical()
    print("PASS k=116, prime 563; infinity, both projections and base-point exclusion")
