"""Trace downstream AxisFlow errors after a failed Lake build.

Only the unbuilt modules are combined. The temporary file never produces an
olean or changes the outcome of the regular checks. A wider import scope or
a preceding error can change the messages, so reproduce them in the normal
build before relying on them.
"""

from bisect import bisect_right
from graphlib import TopologicalSorter
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parent
PATTERNS = ROOT / "Patterns"
ARTIFACTS = ROOT / ".lake" / "build" / "lib" / "lean" / "Patterns"
IMPORT = re.compile(r"^import ([\w.]+)$", re.MULTILINE)
LOCATION = re.compile(r"^(?:.*[/\\])?AxisFlowDiagnostics\.lean:(\d+):(\d+): (.*)$")


def combine(paths):
    sources = {}
    for path in paths:
        name = "Patterns." + path.stem
        sources[name] = path.read_text(encoding="utf-8")
    imports = {name: set(IMPORT.findall(src)) for name, src in sources.items()}
    graph = {name: sorted(deps & sources.keys()) for name, deps in imports.items()}
    external = set().union(*imports.values()) - sources.keys()
    lines = ["import " + name for name in sorted(external)]
    starts, names = [], []
    for name in TopologicalSorter(graph).static_order():
        body = IMPORT.sub("", sources[name]).splitlines()
        if body.count("noncomputable section") != 1:
            raise ValueError(f"Review the section structure in {name}")
        names.append(name.replace(".", "/") + ".lean")
        starts.append(len(lines) + 1)
        lines.extend(body)
        lines.append("end")
    return "\n".join(lines) + "\n", starts, names


def report(lines, starts, names):
    for line in lines:
        match = LOCATION.match(line)
        if match:
            row, column, message = match.groups()
            index = bisect_right(starts, int(row)) - 1
            if index >= 0:
                local = int(row) - starts[index] + 1
                level, sep, rest = message.partition(": ")
                level = level.partition("(")[0]
                if sep and level in ("warning", "error", "info"):
                    print(f"{level}: {names[index]}:{local}:{column}: {rest}")
                    continue
        print(line)


def main():
    paths = sorted(
        path for path in PATTERNS.glob("AxisFlow*.lean")
        if path.stem != "AxisFlowAll" and not (ARTIFACTS / (path.stem + ".olean")).is_file()
    )
    if not paths:
        print("No unbuilt AxisFlow source files.")
        return 0
    src, starts, names = combine(paths)
    print(f"Diagnostic pass over {len(names)} unbuilt modules.", flush=True)
    with TemporaryDirectory(dir=ROOT / ".lake") as folder:
        path = Path(folder) / "AxisFlowDiagnostics.lean"
        path.write_text(src, encoding="utf-8")
        result = subprocess.run(
            ["lake", "env", "lean", "-DmaxErrors=800", str(path)], cwd=ROOT, encoding="utf-8",
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        report(result.stdout.splitlines(), starts, names)
        return result.returncode


if __name__ == "__main__":
    sys.exit(main())
