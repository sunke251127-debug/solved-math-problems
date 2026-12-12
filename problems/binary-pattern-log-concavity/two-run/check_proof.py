"""Rebuild the four integer certificates, then run independent checks."""

from pathlib import Path
import subprocess
import sys


if __name__ == "__main__":
    folder = Path(__file__).resolve().parent
    if sys.version_info < (3, 10):
        raise SystemExit("Use Python 3.10 or newer.")
    for name in ("verify_columns.py", "verify_tiling_lc.py", "verify_local_slope.py",
                 "verify_insertion.py", "verify_unified.py"):
        print(f"\n== {name} ==", flush=True)
        subprocess.run([sys.executable, "-B", "-E", "-S", str(folder / name)],
                       cwd=folder, check=True)
    print("\nAll four integer certificates and the independent checks passed.")
