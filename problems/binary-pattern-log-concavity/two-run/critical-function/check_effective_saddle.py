"""Certified finite lattice estimates in the contact band, simultaneously for all k>=384."""
import sys
from grid_checks import saddle


def verify(jobs=3):
    saddle("effective_saddle.cpp", jobs)


if __name__ == "__main__":
    verify(int(sys.argv[1]) if len(sys.argv) > 1 else 3)
