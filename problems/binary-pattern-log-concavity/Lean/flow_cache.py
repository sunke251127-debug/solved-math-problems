"""List the common Lean targets and fingerprint their local imports for CI.

The workflow also keys on the toolchain, dependency manifest, Lake settings
and the sources outside the active families. Lake still checks the targets
on a cache hit. No test or audit output is included.
"""

from hashlib import sha256
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parent
TARGETS = (
    "Patterns.AxisBandOrdinary",
    "Patterns.AxisBandGain",
    "Patterns.AxisPressureAll",
    "Patterns.AxisFlowCoreWitness",
    "Patterns.AxisFlowFrameEstimate",
    "Patterns.AxisFlowOnlyShortRows",
    "Patterns.AxisFlowRegularFloor",
    "Patterns.AxisFlowShort",
    "Patterns.AxisFlowStairShort",
    "Patterns.AxisFlowSlopeStability",
)
IMPORT = re.compile(r"^(?:(?:public|meta) +)*import +([^\n]+)", re.MULTILINE)


def fingerprint(root, targets):
    """Include every project module reachable from these entry points."""
    todo = set(targets)
    hashes = {}
    while todo:
        name = todo.pop()
        if name in hashes:
            continue
        path = root.joinpath(*name.split(".")).with_suffix(".lean")
        data = path.read_bytes()
        hashes[name] = sha256(data).hexdigest()
        for line in IMPORT.findall(data.decode("utf-8-sig")):
            for child in line.partition("--")[0].split():
                if child.startswith("Patterns."):
                    todo.add(child)

    key = sha256()
    for name in sorted(hashes):
        key.update(f"{name} {hashes[name]}\n".encode())
    return key.hexdigest(), len(hashes)


if __name__ == "__main__":
    digest, size = fingerprint(ROOT, TARGETS)
    print(f"flow_key={digest}")
    print(f"flow_modules={size}")
    print("flow_targets=" + " ".join(TARGETS))
