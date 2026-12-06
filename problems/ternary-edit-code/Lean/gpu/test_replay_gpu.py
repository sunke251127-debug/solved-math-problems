"""Run fixture and mutation checks for the GPU replay protocol."""

import argparse
import gzip
import json
import os
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory
import unittest

import replay_gpu as replay


def write_fixture(root, job=58, slot=0, hi=19356, raw=b"", offsets=None):
    name = f"J{job:03}"
    directory = root / name
    directory.mkdir(parents=True, exist_ok=True)
    archive = directory / (name + ".bin.gz")
    idx = directory / (name + ".bin.idx")
    archive.write_bytes(gzip.compress(raw, mtime=0))
    if offsets is None:
        offsets = [0] * hi + [len(raw)]
    idx.write_bytes(struct.pack("<" + "Q" * len(offsets), *offsets))
    receipt = directory / "receipt.json"
    receipt.write_text(json.dumps({
        "job_id": job,
        "result": {"status": "UNSAT", "slot": slot, "lo": 0, "hi": hi, "bytes": len(raw)},
        "transfers": {p.name: replay.digest(p) for p in (archive, idx)},
    }), encoding="utf-8")
    return receipt


class TransportTests(unittest.TestCase):
    def test_receipt_binding(self):
        with TemporaryDirectory() as tmp:
            path = write_fixture(Path(tmp), hi=1)
            with self.assertRaisesRegex(ValueError, "local job"):
                replay.manifest(path, 57)

    def test_index_is_bound_to_raw_size(self):
        with TemporaryDirectory() as tmp:
            path = write_fixture(Path(tmp), hi=2, raw=b"\x09", offsets=[0, 2, 1])
            _, lo, hi, n, _, index = replay.manifest(path, 58)
            with self.assertRaisesRegex(ValueError, "offset"):
                replay.segments(index, lo, hi, n, 16)

    def test_transfer_hash(self):
        with TemporaryDirectory() as tmp:
            path = write_fixture(Path(tmp), hi=1)
            path.with_name("J058.bin.gz").write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "SHA-256"):
                replay.manifest(path, 58)

    def test_subtrees_stay_whole(self):
        with TemporaryDirectory() as tmp:
            path = write_fixture(Path(tmp), hi=4, raw=bytes(9), offsets=[0, 1, 7, 7, 9])
            _, lo, hi, n, _, index = replay.manifest(path, 58)
            parts = replay.segments(index, lo, hi, n, 3)
            self.assertEqual(parts, [replay.Segment(0, 1, 1), replay.Segment(1, 2, 6),
                                     replay.Segment(2, 4, 2)])


def lean_tests():
    env = {**os.environ, "LEAN_NUM_THREADS": "1"}
    # Use dedicated validation modules and leave the released J058 proof alone.
    proof = (replay.HERE / "ReplayChecks.lean").read_text(encoding="utf-8")
    replay.keep_source(replay.SOURCES / "Validation.lean", proof)
    light = (proof.replace("import EditCode.GPUReplay", "import EditCode.GPULightBridge")
             .replace("GPUReplay.Validation", "GPUReplay.LightValidation")
             .replace("open EditCode.GPU", "open EditCode.GPULight"))
    replay.keep_source(replay.SOURCES / "LightValidation.lean", light)
    subprocess.run(["lake", "build", "GPUReplay.Validation", "GPUReplay.LightValidation"],
                   cwd=replay.ROOT, env=env, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="also compile the positive and negative Lean checks")
    args = parser.parse_args()
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TransportTests)
    if not unittest.TextTestRunner().run(suite).wasSuccessful():
        raise SystemExit(1)
    if args.lean:
        lean_tests()
