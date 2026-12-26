"""Compile and run every finite lattice box in the middle region for 5<=k<=239, in all directions."""
import sys
from grid_checks import grid


def main(jobs=3):
    grid("discrete_grid.cpp", jobs, 5, 2, 64)


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 3)
