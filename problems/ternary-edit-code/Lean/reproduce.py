"""Rebuild the published Lean proof from its sources and matrix certificates."""

import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

from gpu import replay_gpu


ROOT = Path(__file__).resolve().parent
REGISTRY = ROOT / "replay" / "MatrixReplay" / "Resolved.lean"
CERTIFICATES = ROOT / "gpu" / "certificates"
SMOKE_JOB = 57
EXPECTED_AXIOMS = {
    "propext", "Classical.choice", "Lean.ofReduceBool", "Lean.trustCompiler", "Quot.sound"
}


def published_jobs():
    imports = re.findall(r"^import (GPUReplay|MatrixReplay|CatalogueReplay)\.J(\d{3})$",
                         REGISTRY.read_text("utf-8"), re.MULTILINE)
    if [int(index) for _, index in imports] != list(range(123)):
        raise ValueError("The matrix proof must cover each of the 123 jobs exactly once")
    return [int(index) for backend, index in imports if backend == "GPUReplay"]


def prepare(jobs):
    receipts = {j: CERTIFICATES / f"J{j:03}" / "receipt.json" for j in jobs}
    missing = [f"J{j:03}" for j, path in receipts.items() if not path.is_file()]
    if missing:
        raise ValueError(f"{len(missing)} missing certificate receipts, including {', '.join(missing[:4])}. "
                         "Run python gpu/install_certificates.py from the Lean directory.")
    for j, receipt in receipts.items():
        replay_gpu.emit(receipt, j, 4 * replay_gpu.BLOCK)


def write_smoke_test():
    """Check a genuine 20,894-node CUDA transcript with the numerical Lean checker."""
    label = f"J{SMOKE_JOB:03}"
    receipt = CERTIFICATES / label / "receipt.json"
    slot, lo, hi, _, _, _ = replay_gpu.manifest(receipt, SMOKE_JOB)
    source = (replay_gpu.SOURCES / (label + ".lean")).read_text("utf-8")
    payload = re.search(r'include_str "(J057/[0-9a-f]{64}\.txt)"', source)
    if payload is None:
        raise ValueError("Expected one certificate chunk for the smoke job")
    replay_gpu.keep_source(replay_gpu.SOURCES / "CertificateSmoke.lean", f"""import EditCode.GPULight

namespace GPUReplay.CertificateSmoke
open EditCode.GPULight
private def bytes : ByteArray :=
  ⟨(include_str "{payload[1]}").toUTF8.data.map (fun c => c - 65)⟩
theorem checked :
    check {SMOKE_JOB} {slot} {lo} {hi} bytes = true ∧
    limit {SMOKE_JOB} {slot} ≤ {hi} ∧
    check {SMOKE_JOB} {slot} {lo} {hi} ByteArray.empty = false := by native_decide
end GPUReplay.CertificateSmoke
""")


def audit(lake, env):
    proof = """import Exact
#check EditCode.maximum_thirty_five
example :
    (∃ xs : List EditCode.Word, EditCode.ValidCode xs ∧ xs.length = 35) ∧
    (∀ xs : List EditCode.Word, EditCode.ValidCode xs → xs.length ≤ 35) :=
  EditCode.maximum_thirty_five
#print axioms EditCode.maximum_thirty_five
"""
    run = subprocess.run([lake, "env", "lean", "--stdin"], input=proof, text=True,
                         cwd=ROOT, env=env, encoding="utf-8", stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT)
    # A redirected Windows console may use a code page without Lean's symbols.
    encoding = sys.stdout.encoding or "utf-8"
    print(run.stdout.encode(encoding, errors="backslashreplace").decode(encoding), flush=True)
    run.check_returncode()
    match = re.search(r"'EditCode\.maximum_thirty_five' depends on axioms:\s*\[([^\]]*)\]",
                      run.stdout)
    if not match or {a.strip() for a in match[1].split(",")} != EXPECTED_AXIOMS:
        raise ValueError("Unexpected axiom dependencies of the final declaration")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--smoke", action="store_true",
                        help="check the 35-word witness and one nonempty matrix certificate")
    parser.add_argument("--prepare-only", action="store_true",
                        help="verify receipt hashes and unpack the Lean certificate sources")
    # On Windows, concurrent native link jobs can contend for the same DLL hash.
    default_threads = 1 if os.name == "nt" else 2
    parser.add_argument("--threads", type=int, default=default_threads,
                        help="Lean worker threads (default: 1 on Windows, 2 elsewhere)")
    args = parser.parse_args()
    if args.threads < 1:
        parser.error("--threads must be positive")
    try:
        jobs = [SMOKE_JOB] if args.smoke else published_jobs()
        prepare(jobs)
        if args.smoke:
            write_smoke_test()
        print(f"Prepared and verified the transport hashes for {len(jobs)} certificate(s).", flush=True)
        if args.prepare_only:
            return
        lake = shutil.which("lake")
        if lake is None:
            parser.error("Install the Lean toolchain named in lean-toolchain and put lake on PATH")
        env = {**os.environ, "LEAN_NUM_THREADS": str(args.threads)}
        lib = str(ROOT / ".lake" / "build" / "lib" / "lean")
        if os.name == "nt":
            env["PATH"] = lib + os.pathsep + env.get("PATH", "")
        else:
            # The numerical tactics use the native libraries built in this package.
            for var in ("LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH"):
                env[var] = lib + (os.pathsep + env[var] if env.get(var) else "")
        targets = ["EditCode.Lower", "GPUReplay.CertificateSmoke"] if args.smoke else ["Exact"]
        subprocess.run([lake, "build", *targets], cwd=ROOT, env=env, check=True)
        if args.smoke:
            print("Lean checked the two 35-word witnesses and the J057 certificate.", flush=True)
        else:
            audit(lake, env)
            print("Lean verified E_3(6,3) = 35.", flush=True)
    except (OSError, EOFError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"Verification failed: {error}\n")


if __name__ == "__main__":
    main()
