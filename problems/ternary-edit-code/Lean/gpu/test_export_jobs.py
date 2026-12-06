"""Exercise the input validator against a flipped graph bit and reordered records."""

from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import export_jobs


class ExportInputTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.jobs = (export_jobs.HERE / "jobs.txt").read_text(encoding="ascii")
        cls.catalogue = (export_jobs.HERE / "catalogue.txt").read_text(encoding="ascii")
        cls.graph_cache = patch.object(export_jobs, "graph", lru_cache(maxsize=2)(export_jobs.graph))
        cls.graph_cache.start()
        cls.addClassCleanup(cls.graph_cache.stop)

    def reject(self, jobs, catalogue, error):
        with TemporaryDirectory() as temp:
            left = Path(temp) / "jobs.txt"
            right = Path(temp) / "catalogue.txt"
            left.write_text(jobs, encoding="ascii")
            right.write_text(catalogue, encoding="ascii")
            with self.assertRaisesRegex(ValueError, error):
                export_jobs.verify(left, right)

    def test_flipped_bit(self):
        lines = self.jobs.splitlines()
        row = lines[2].split()
        row[2] = f"{int(row[2], 16) ^ 1:016x}"
        lines[2] = " ".join(row)
        self.reject("\n".join(lines), self.catalogue, "adjacency mismatch at 0 0")

    def test_wrong_anchor(self):
        changed = self.jobs.replace("J 54 A 159 ", "J 54 A 156 ", 1)
        self.reject(changed, self.catalogue, "differs at J054")

    def test_swapped_catalogue_ids(self):
        changed = self.catalogue.replace("C 1 0 0\nC 1 1 1", "C 1 0 1\nC 1 1 0", 1)
        self.reject(self.jobs, changed, "size 1 index 0")


if __name__ == "__main__":
    unittest.main()
