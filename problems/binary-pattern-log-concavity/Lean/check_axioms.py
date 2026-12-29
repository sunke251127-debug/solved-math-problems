"""Compare Lean's axiom output against the reviewed dependency list.

Run from the Lean directory after a successful build. By default this runs
#print axioms for each declaration in one Lean process. Pass --batch for
a shared traversal of the kernel environment, a log for saved output, or
--list-only to check the names and order without starting Lean.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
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


def reports(output):
    """Join only Lean's line breaks within a complete, known axiom list."""
    for suffix in PROFILES.values():
        if ", " in suffix:
            wrapped = suffix.replace(", ", ",\n ")
            output = output.replace(wrapped + "\n", suffix + "\n")
    return output.splitlines(keepends=True)


def compare(left, right, source):
    if left != right:
        diff = difflib.unified_diff(left, right, fromfile="AxiomProfiles.txt", tofile=source, n=2)
        sys.stderr.writelines(diff)
        raise ValueError(f"Mismatch in {source}")


def groups(source, jobs):
    """Split only plain #print requests, retaining the exact import in each run."""
    if jobs < 1:
        raise ValueError("--jobs must be positive")
    code = [line for line in source.splitlines() if line.strip() and not line.startswith("--")]
    if not code or code[0] != "import Patterns" or any(
            not line.startswith("#print axioms Patterns.") for line in code[1:]):
        raise ValueError("Grouped audit requires import Patterns and plain #print axioms requests")
    requests = code[1:]
    # Interleave expensive neighboring proofs instead of piling them into one job.
    return [requests[i::jobs] for i in range(min(len(requests), jobs))]


def check_group(lines, entries):
    """Run Lean's original commands and compare every report, in order."""
    code = "import Patterns\n" + "".join(f"{line}\n" for line in lines)
    run = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=HERE, input=code,
                         stdout=subprocess.PIPE, encoding="utf-8")
    if run.returncode:
        sys.stderr.write(run.stdout)
        raise ValueError(f"Lean failed in group beginning with {lines[0]}")
    wanted = [entries[line.removeprefix("#print axioms ")] for line in lines]
    compare(wanted, reports(run.stdout), f"Lean output for {lines[0]} ...")
    return len(lines)


def parallel(source, entries, jobs):
    parts = groups(source, jobs)
    with ThreadPoolExecutor(max_workers=len(parts)) as pool:
        tasks = [pool.submit(check_group, part, entries) for part in parts]
        checked = 0
        for task in as_completed(tasks):
            checked += task.result()
            print(f"{checked}/{len(entries)} declarations checked.", flush=True)
    if checked != len(entries):
        raise ValueError("Incomplete parallel audit")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    choose = parser.add_mutually_exclusive_group()
    choose.add_argument("--list-only", action="store_true", help="compare the two declaration lists")
    choose.add_argument("--batch", action="store_true", help="share dependency traversals in Lean")
    choose.add_argument("--jobs", type=int, help="run this many Lean processes in parallel")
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

    if options.jobs is not None:
        parallel(source, entries, options.jobs)
        print(f"Exact axiom dependencies verified for {len(entries)} declarations.")
        return
    if options.log is not None:
        output = options.log.read_text(encoding="utf-8-sig")
    else:
        if options.batch:
            groups(source, 1)  # The batch reader accepts only the same plain requests.
        driver = "BatchAudit.lean" if options.batch else "Audit.lean"
        command = ["lake", "env", "lean", driver]
        run = subprocess.run(command, cwd=HERE, stdout=subprocess.PIPE, encoding="utf-8")
        if run.returncode:
            sys.stderr.write(run.stdout)
            raise SystemExit(run.returncode)
        output = run.stdout
    compare(list(entries.values()), reports(output), "Lean output")
    print(f"Exact axiom dependencies verified for {len(entries)} declarations.")


if __name__ == "__main__":
    try:
        main()
    except ValueError as error:
        raise SystemExit(str(error)) from error
