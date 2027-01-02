"""CI smoke tests. The expensive grid and direct certificates run separately."""
import json
from pathlib import Path
import subprocess
import sys

from verify import SUITES


ROOT = Path(__file__).resolve().parent


def check_endpoint_flags():
    """At a long-word threshold equality is approached only at infinity."""
    result = subprocess.run(
        [sys.executable, "-B", "-E", "-S", "-X", "utf8", str(ROOT / "zeta_value.py"),
         "--digits", "12", "--json", "1", "2", "3", "4", "5"],
        cwd=ROOT, check=True, stdout=subprocess.PIPE, encoding="utf-8",
    )
    rows = [json.loads(line) for line in result.stdout.splitlines()]
    table = {(r["P"], r["endpoint"]): r for r in rows}
    assert len(table) == len(rows) == 15
    for p in range(1, 6):
        for method in ("env", "all"):
            assert table[p, method]["included"] is True
        column = table[p, "col"]
        assert column["included"] is (column["n"] == "infinity")
        assert column["included"] is (p in (1, 2))
    assert table[4, "all"]["bracket"] == table[5, "env"]["bracket"]
    assert table[4, "env"]["n"] == "infinity"
    assert table[5, "env"]["n"] == [14]
    print("Checked the endpoint flags and witnesses at P=1..5.", flush=True)


def check_two_endpoints():
    """Distinguish an unbounded safe tail from a finite verified window."""
    p = 381289
    result = subprocess.run(
        [sys.executable, "-B", "-E", "-S", "-X", "utf8", str(ROOT / "single_value.py"),
         str(p), "116", "123", "124", "--digits", "6", "--json"],
        cwd=ROOT, check=True, stdout=subprocess.PIPE, encoding="utf-8",
    )
    a, b, c = [json.loads(line) for line in result.stdout.splitlines()]
    assert a["through"] is None and a["recovery"]["n"] == [8822756]
    assert b["through"] is None and b["recovery"]["n"] == [9292418]
    assert c["through"] == 231*p*p and c["entry"] and c["recovery"] is None
    print("Checked the recovery lengths and window at K=116,123,124.", flush=True)


def run_check(name):
    result = subprocess.run(
        [sys.executable, "-B", "-E", "-S", "-X", "utf8", str(ROOT / f"{name}.py")],
        cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        encoding="utf-8",
    )
    if result.returncode:
        print(result.stdout, flush=True)
        result.check_returncode()
    return result.stdout


def compare_short_reports():
    """Recompute deterministic rational bounds, preserving the submitted reports."""
    names = ("discrete_small", "medium_small", "envelope_tails", "discrete_tails",
             "frontier_tails", "effective_tails", "medium_tails", "two_bounds", "two_witness",
             "two_short", "two_structure", "two_derivative", "two_derivative_middle",
             "long_lattice", "short_finite", "two_structure_tail", "mid_finite",
             "mid_finite_low", "mid_finite_tail", "short_scale", "long_scale",
             "compact_bound", "uniform_high", "high_small",
             "uniform_ceiling", "axis_scale",
             "axis_bridge", "mid_finite_pair_low", "mid_finite_tail_low",
             "two_inventory", "two_search_check", "two_search_ulc", "two_search_flat",
             "two_cone_limits", "two_four_edge", "two_four_limits", "two_four_check")
    for name in names:
        expected = (ROOT / "verification" / f"{name}.txt").read_text(encoding="utf-8")
        if run_check(name).splitlines() != expected.splitlines():
            raise RuntimeError(f"Rational bounds differ from the published report for {name}")
    print(f"Reproduced {len(names)} short rational reports.", flush=True)


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    # Keep the published records unchanged, even on a failed check.
    tests = {name for group in SUITES.values() for name in group.split()}
    for name in sorted(tests):
        for path in (ROOT / f"{name}.py", ROOT / "verification" / f"{name}.txt"):
            if not path.is_file() or not path.stat().st_size:
                raise FileNotFoundError(path)
    print(f"Located {len(tests)} certificate programs and reports.", flush=True)
    check_endpoint_flags()
    check_two_endpoints()
    compare_short_reports()
    names = ["check_window_records", "check_zeta_value",
             *SUITES["return"].split(), *SUITES["phase"].split()]
    for name in names:
        print(f"Checking {name}", flush=True)
        output = run_check(name)
        lines = [line for line in output.splitlines() if line.startswith("PASS ")]
        if not lines:
            raise RuntimeError(f"No completion marker for {name}")
        print(lines[-1], flush=True)
    print(f"Passed {len(names)} checks. Large certificates were not regenerated.")


if __name__ == "__main__":
    main()
