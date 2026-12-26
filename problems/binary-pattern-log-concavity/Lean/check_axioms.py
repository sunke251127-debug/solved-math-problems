"""Compare Lean's axiom output against the reviewed dependency list.

Run from the Lean directory after a successful build. By default this runs
Lean once. Pass a log to check saved output, or --list-only to check the
names and order without starting Lean.
"""

import argparse
import difflib
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent
PROFILES = {
    "standard": " depends on axioms: [propext, Classical.choice, Quot.sound]",
    "without_choice": " depends on axioms: [propext, Quot.sound]",
    "only_propext": " depends on axioms: [propext]",
    "no_axioms": " does not depend on any axioms",
}


def expected(path):
    """Each line has one dependency profile and one fully qualified name."""
    result = {}
    for i, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if line.startswith("#") or not line:
            continue
        fields = line.split()
        if len(fields) != 2 or fields[0] not in PROFILES or not fields[1].startswith("Patterns."):
            raise ValueError(f"Invalid axiom entry at {path}:{i}: {line!r}")
        profile, name = fields
        if name in result:
            raise ValueError(f"Duplicate declaration at {path}:{i}: {name}")
        result[name] = f"'{name}'{PROFILES[profile]}\n"
    if not result:
        raise ValueError(f"No declarations listed in {path}")
    return result


def compare(left, right, source):
    if left != right:
        diff = difflib.unified_diff(left, right, fromfile="AxiomProfiles.txt", tofile=source, n=2)
        sys.stderr.writelines(diff)
        raise ValueError(f"Mismatch in {source}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    choose = parser.add_mutually_exclusive_group()
    choose.add_argument("--list-only", action="store_true", help="compare the two declaration lists")
    choose.add_argument("log", nargs="?", type=Path, help="saved output of lake env lean Audit.lean")
    options = parser.parse_args()
    entries = expected(HERE / "AxiomProfiles.txt")
    source = (HERE / "Audit.lean").read_text(encoding="utf-8")
    names = [line.removeprefix("#print axioms ") for line in source.splitlines()
             if line.startswith("#print axioms ")]
    compare([f"{s}\n" for s in entries], [f"{s}\n" for s in names], "Audit.lean")
    if options.list_only:
        print(f"{len(entries)} declarations in the same order. No Lean output checked.")
        return

    if options.log is not None:
        output = options.log.read_text(encoding="utf-8-sig")
    else:
        command = ["lake", "env", "lean", "Audit.lean"]
        run = subprocess.run(command, cwd=HERE, stdout=subprocess.PIPE, encoding="utf-8")
        if run.returncode:
            sys.stderr.write(run.stdout)
            raise SystemExit(run.returncode)
        output = run.stdout
    compare(list(entries.values()), output.splitlines(keepends=True), "Lean output")
    print(f"Exact axiom dependencies verified for {len(entries)} declarations.")


if __name__ == "__main__":
    try:
        main()
    except ValueError as error:
        raise SystemExit(str(error)) from error
