"""Regression tests for Lean's printed dependency lists."""

import unittest

from check_axioms import reports


NAME = "'Patterns.Weighted.AxisFlow.PairFrame.raised_forward_distortion'"
ONE = NAME + " depends on axioms: [propext, Classical.choice, Quot.sound]\n"
WRAPPED = NAME + " depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
NEXT = "'Patterns.next' does not depend on any axioms\n"


class PrintedAxioms(unittest.TestCase):
    def test_lean_layouts(self):
        self.assertEqual(reports(ONE + NEXT), [ONE, NEXT])
        self.assertEqual(reports(WRAPPED + NEXT), [ONE, NEXT])
        reduced = ONE.replace("Classical.choice, ", "")
        self.assertEqual(reports(reduced.replace(", ", ",\n ")), [reduced])

    def test_dependencies_must_match(self):
        for output in (
            WRAPPED.replace(" Classical.choice,\n", ""),
            WRAPPED.replace("Quot.sound", "Quot.sound,\n extraAxiom"),
            WRAPPED.replace("Quot.sound", "unexpected"),
            WRAPPED.replace("propext,\n Classical.choice", "Classical.choice,\n propext"),
            WRAPPED.replace(" Classical.choice,", "  Classical.choice,"),
        ):
            with self.subTest(output=output):
                self.assertNotEqual(reports(output), [ONE])

    def test_no_unrelated_output_is_skipped(self):
        for output in (
            WRAPPED + "warning: extra output\n" + NEXT,
            WRAPPED.replace(" Classical.choice", "warning: extra output\n Classical.choice") + NEXT,
            WRAPPED + "\n" + NEXT,
            WRAPPED + WRAPPED + NEXT,
            WRAPPED,
            NEXT + WRAPPED,
            WRAPPED + NEXT.rstrip(),
        ):
            with self.subTest(output=output):
                self.assertNotEqual(reports(output), [ONE, NEXT])


if __name__ == "__main__":
    unittest.main()
