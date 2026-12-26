"""Two-step support offsets and the angular integral in 20-double.md."""
from grid_checks import compiled, evaluate


if __name__ == "__main__":
    if not __debug__: raise SystemExit("requires assertions")
    for src, titles in [
        ("two_double.cpp",[f"g {i} pass" for i in range(5)]),
        ("two_double_offset.cpp",["l<=19 leaves","l<=35 leaves"]),
    ]:
        with compiled(src) as exe:
            lines = evaluate(exe).splitlines()
        assert len(lines) == len(titles)
        for title, line in zip(titles, lines):
            assert line.startswith(f"PASS {title} ")
            print(line, flush=True)
    print("PASS p=2, all four directions")
