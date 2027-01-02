"""Run the rank-three comparisons, independent replays and small tests."""

import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent


def main():
    if sys.version_info < (3, 10) or not __debug__:
        raise RuntimeError("Use Python 3.10+ without -O")
    compiler = shutil.which("g++")
    if not compiler:
        raise RuntimeError("The independent checks require g++ with __int128_t")
    with tempfile.TemporaryDirectory(prefix="screening-split-") as scratch:
        run = Path(scratch)
        for name in ("local", "high", "symbolic", "newton", "three", "test", "base", "replay"):
            stem = "split_" + name
            print("Running", stem, flush=True)
            if name in ("base", "replay"):
                shutil.copyfile(HERE / (stem + ".cpp"), run / (stem + ".cpp"))
                exe = run / (stem + (".exe" if os.name == "nt" else ""))
                subprocess.run(
                    [
                        compiler,
                        "-std=c++17",
                        "-O3",
                        "-pedantic",
                        "-Wall",
                        "-Wextra",
                        stem + ".cpp",
                        "-o",
                        exe.name,
                    ],
                    cwd=run,
                    check=True,
                )
                subprocess.run([str(exe)], cwd=run, check=True)
            else:
                subprocess.run(
                    [sys.executable, "-B", "-S", "-X", "utf8", str(HERE / (stem + ".py"))],
                    cwd=run,
                    check=True,
                )


if __name__ == "__main__":
    main()
