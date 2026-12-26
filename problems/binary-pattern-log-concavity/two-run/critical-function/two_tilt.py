"""Free single-tile parameter for the shifted integral in 19-tilt.md."""
from grid_checks import compiled, evaluate


if __name__ == "__main__":
    if not __debug__: raise SystemExit("requires assertions")
    with compiled("two_tilt.cpp") as exe:
        rows = evaluate(exe).splitlines()
    assert len(rows) == 10
    for i, (p, t) in enumerate([(p, t) for t in range(6)
                                for p in ("2..2", "3..24") if p != "2..2" or t < 4]):
        assert rows[i].startswith(f"PASS {p} t {t} {t+1} leaves ")
        print(rows[i])
    print("PASS both shifted ranges")
