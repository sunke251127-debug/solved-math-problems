"""Run the finite-grid high-column interval certificate, with a complete tiling of the domain."""
import sys
from grid_checks import high


def verify(jobs=3):
    high("discrete_high.cpp", jobs)


if __name__ == "__main__":
    verify(int(sys.argv[1]) if len(sys.argv) > 1 else 3)
