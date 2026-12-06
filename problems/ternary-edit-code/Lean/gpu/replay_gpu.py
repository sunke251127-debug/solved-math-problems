"""Check downloaded CUDA tree certificates with the local Lean project."""

import argparse
from dataclasses import dataclass
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
from tempfile import NamedTemporaryFile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SOURCES = ROOT / ".lake" / "gpu-replay" / "src" / "GPUReplay"
DISPATCH = ROOT / ".lake" / "gpu-replay" / "dispatch.json"
BLOCK = 1024 * 1024
TRANSLATE = bytes.maketrans(bytes(range(18)), b"ABCDEFGHIJKLMNOPQR")
LEGACY = {54, 56, 58}


@dataclass(frozen=True)
class Segment:
    lo: int
    hi: int
    size: int


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def number(value, name):
    if type(value) is not int or value < 0:
        raise ValueError(f"invalid nonnegative integer for {name}")
    return value


def manifest(receipt, job):
    label = f"J{job:03}"
    data = json.loads(receipt.read_text(encoding="utf-8"))
    if receipt.parent.name != label or number(data["job_id"], "job_id") != job:
        raise ValueError("receipt does not belong to its local job")
    result = data["result"]
    if result["status"].upper() != "UNSAT":
        raise ValueError("missing UNSAT tree")
    if "job" in result and result["job"] not in (job, label):
        raise ValueError("wrong job in result")
    if "job_id" in result and number(result["job_id"], "result.job_id") != job:
        raise ValueError("wrong job ID in result")
    slot, lo, hi, size = [number(result[key], key) for key in ("slot", "lo", "hi", "bytes")]
    if not (0 <= slot < 9 and lo == 0 and hi <= 19356):
        raise ValueError("invalid full-job range or cell")
    archive, index = label + ".bin.gz", label + ".bin.idx"
    declared = data["transfers"]
    if set(declared) not in ({archive}, {archive, index}):
        raise ValueError("unexpected or missing transfer files")
    for name, expected in declared.items():
        actual = digest(receipt.parent / name)
        if not re.fullmatch("[0-9a-f]{64}", expected) or actual != expected:
            raise ValueError(f"transfer SHA-256 mismatch for {name}")
    if "jobs_sha256" in data and data["jobs_sha256"] != digest(HERE / "jobs.txt"):
        raise ValueError("receipt refers to a different local jobs.txt")
    index_path = receipt.parent / index if index in declared else None
    return slot, lo, hi, size, receipt.parent / archive, index_path


def segments(index_path, lo, hi, size, chunk_bytes):
    if not index_path:
        return [Segment(lo, hi, size)]
    raw = index_path.read_bytes()
    if len(raw) != 8 * (hi - lo + 1):
        raise ValueError("index length mismatch")
    offsets = [x for (x,) in struct.iter_unpack("<Q", raw)]
    if offsets[0] != 0 or offsets[-1] != size or any(a > b for a, b in zip(offsets, offsets[1:])):
        raise ValueError("invalid subtree offsets")
    start = 0
    work = []
    for i in range(hi - lo):
        if i != start and offsets[i + 1] - offsets[start] > chunk_bytes:
            work.append(Segment(lo + start, lo + i, offsets[i] - offsets[start]))
            start = i
    work.append(Segment(lo + start, hi, size - offsets[start]))
    return work


def keep_source(path, content):
    raw = content.encode("utf-8")
    if path.is_file() and path.read_bytes() == raw:
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    with NamedTemporaryFile(dir=path.parent, delete=False) as f:
        temp = Path(f.name)
        f.write(raw)
    try:
        temp.replace(path)
    finally:
        temp.unlink(missing_ok=True)


def read_segment(archive, size, directory):
    directory.mkdir(parents=True, exist_ok=True)
    with NamedTemporaryFile(dir=directory, delete=False) as f:
        temp = Path(f.name)
        try:
            remaining = size
            sha = hashlib.sha256()
            while remaining:
                raw = archive.read(min(remaining, BLOCK))
                if not raw:
                    raise ValueError("truncated tree")
                if max(raw) > 17:
                    raise ValueError("unsupported GPU opcode")
                printable = raw.translate(TRANSLATE)
                sha.update(printable)
                f.write(printable)
                remaining -= len(raw)
        except BaseException:
            f.close()
            temp.unlink(missing_ok=True)
            raise
    destination = directory / (sha.hexdigest() + ".txt")
    try:
        if not destination.exists() or digest(destination) != sha.hexdigest():
            temp.replace(destination)
    finally:
        temp.unlink(missing_ok=True)
    return destination


def interface(job):
    if job in LEGACY:
        return "EditCode.GPUReplay", "EditCode.GPU"
    return "EditCode.GPULightBridge", "EditCode.GPULight"


def leaf_source(job, slot, seg, name, payload):
    module, api = interface(job)
    checker = "blocked_of_check" if job in LEGACY else api + ".blocked_of_check"
    return f"""import {module}

namespace GPUReplay
open EditCode.GPU

private def bytes : ByteArray :=
  ⟨(include_str "{payload}").toUTF8.data.map (fun c => c - 65)⟩

theorem {name} : Blocked {job} {slot} {seg.lo} {seg.hi} :=
  {checker} (bytes := bytes) (by native_decide)

end GPUReplay
"""


def single_source(job, slot, seg, label, payload):
    module, api = interface(job)
    return f"""import {module}

namespace GPUReplay
open EditCode.GPU

private def bytes : ByteArray :=
  ⟨(include_str "{label}/{payload}").toUTF8.data.map (fun c => c - 65)⟩

private theorem verified : {api}.check {job} {slot} {seg.lo} {seg.hi} bytes = true ∧
    {api}.limit {job} {slot} ≤ {seg.hi} := by native_decide

theorem {label} : ResolvedAt {job} :=
  {api}.finish ({api}.blocked_of_check verified.1) verified.2

end GPUReplay
"""


def join_tree(names):
    if len(names) == 1:
        return names[0]
    mid = len(names) // 2
    return f"(join {join_tree(names[:mid])} {join_tree(names[mid:])})"


def emit(receipt, job, chunk_bytes):
    slot, lo, hi, size, archive_path, index_path = manifest(receipt, job)
    ranges = segments(index_path, lo, hi, size, chunk_bytes)
    label = f"J{job:03}"
    directory = SOURCES / label
    # The three original control/checker examples used an explicit single leaf.
    # Keep their published module layout independent of the local build cache.
    inline = len(ranges) == 1 and job not in LEGACY
    imports = []
    facts = []
    with gzip.open(archive_path, "rb") as archive:
        for i, seg in enumerate(ranges):
            leaf = f"B{i:05}"
            name = label + "_" + leaf
            payload = read_segment(archive, seg.size, directory)
            if inline:
                content = single_source(job, slot, seg, label, payload.name)
                continue
            keep_source(directory / (leaf + ".lean"), leaf_source(job, slot, seg, name, payload.name))
            imports.append(f"import GPUReplay.{label}.{leaf}")
            facts.append(name)
        if archive.read(1):
            raise ValueError("trailing tree bytes")
    if inline:
        keep_source(SOURCES / (label + ".lean"), content)
        return label
    head = "\n".join(imports)
    final_api = "finish" if job in LEGACY else "EditCode.GPULight.finish"
    limit_proof = "by native_decide" if job in LEGACY else "by decide +kernel"
    options = "" if job in LEGACY else "set_option maxRecDepth 8000\n\n"
    content = f"""{head}

namespace GPUReplay
open EditCode.GPU

{options}theorem {label} : ResolvedAt {job} :=
  {final_api} {join_tree(facts)} ({limit_proof})

end GPUReplay
"""
    keep_source(SOURCES / (label + ".lean"), content)
    return label


def parse_jobs(spec):
    if spec is None:
        return None
    if spec == "all":
        return set(range(123))
    if spec == "dispatched":
        jobs = json.loads(DISPATCH.read_text(encoding="utf-8-sig"))["gpu_jobs"]
        if not isinstance(jobs, list) or any(type(i) is not int or not 0 <= i < 123 for i in jobs):
            raise ValueError("invalid job IDs in frozen dispatch")
        return set(jobs)
    if spec == "remaining":
        from run_remote import parse_jobs as remote_jobs
        return set(remote_jobs("remaining"))
    ids = set()
    for part in spec.split(","):
        m = re.fullmatch(r"J?(\d{1,3})(?:-J?(\d{1,3}))?", part.strip(), re.I)
        if not m:
            raise ValueError(f"unknown job selection {part}")
        lo = int(m[1])
        hi = int(m[2] or m[1])
        if lo > hi or hi >= 123:
            raise ValueError(f"job index outside range: {part}")
        ids.update(range(lo, hi + 1))
    return ids


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificates", type=Path, default=HERE / "certificates")
    parser.add_argument("--jobs", help="dispatched, all, remaining, or job IDs and inclusive ranges")
    parser.add_argument("--chunk-bytes", type=int, default=4 * BLOCK)
    parser.add_argument("--watch", action="store_true", help="wait for incoming receipts")
    args = parser.parse_args()
    if args.chunk_bytes < 1:
        parser.error("--chunk-bytes must be positive")
    selection = args.jobs
    if args.watch and selection is None and DISPATCH.is_file():
        selection = "dispatched"
    wanted = parse_jobs(selection)
    finished, rejected = set(), {}
    env = {**os.environ, "LEAN_NUM_THREADS": "1"}
    priority = [32, 35, 37, 49, 51, 114, 115, 116, 117, 118, 120]
    rank = {i: at for at, i in enumerate(priority)}
    while True:
        receipts = sorted(args.certificates.glob("J[0-9][0-9][0-9]/receipt.json"))
        receipts.sort(key=lambda p: rank.get(int(p.parent.name[1:]), len(rank)))
        for receipt in receipts:
            job = int(receipt.parent.name[1:])
            if job >= 123 or job in finished or (wanted is not None and job not in wanted):
                continue
            signature = digest(receipt)
            if rejected.get(job) == signature:
                continue
            try:
                label = emit(receipt, job, args.chunk_bytes)
                print(f"Checking GPUReplay.{label}", flush=True)
                subprocess.run(["lake", "build", "GPUReplay." + label], cwd=ROOT, env=env, check=True)
            except (ValueError, OSError, KeyError, EOFError, TypeError, subprocess.CalledProcessError) as e:
                rejected[job] = signature
                print(f"J{job:03} rejected: {e}", file=sys.stderr, flush=True)
            else:
                finished.add(job)
                rejected.pop(job, None)
                print(f"Lean checked GPUReplay.{label}.", flush=True)
        if wanted is not None and wanted <= finished | set(rejected):
            break
        if not args.watch:
            if wanted is not None and (missing := wanted - finished - set(rejected)):
                parser.exit(1, f"Missing receipts: {sorted(missing)}\n")
            break
        if wanted is None and len(finished) == 123:
            break
        time.sleep(15)
    if rejected:
        parser.exit(1, f"Failed local proof jobs: {sorted(rejected)}\n")


if __name__ == "__main__":
    main()
