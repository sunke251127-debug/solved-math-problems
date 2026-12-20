"""CI smoke tests. The expensive grid and direct certificates run separately."""
from pathlib import Path
import subprocess
import sys

from verify import SUITES


ROOT = Path(__file__).resolve().parent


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
    names = ["check_window_records", "check_zeta_value",
             *SUITES["return"].split(), *SUITES["phase"].split()]
    for name in names:
        print(f"Checking {name}", flush=True)
        result = subprocess.run(
            [sys.executable, "-B", "-E", "-S", "-X", "utf8", str(ROOT / f"{name}.py")],
            cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            encoding="utf-8",
        )
        if result.returncode:
            print(result.stdout, flush=True)
            result.check_returncode()
        lines = [line for line in result.stdout.splitlines() if line.startswith("PASS ")]
        if not lines:
            raise RuntimeError(f"No completion marker for {name}")
        print(lines[-1], flush=True)
    print(f"Passed {len(names)} checks. Large certificates were not regenerated.")


if __name__ == "__main__":
    main()
