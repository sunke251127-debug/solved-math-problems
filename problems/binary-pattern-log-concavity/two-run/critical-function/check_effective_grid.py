"""Compile and run outer lattice envelope boxes for 114<=k<=239, in all directions."""
import sys
from grid_checks import grid


def main(jobs=3):
    grid("effective_grid.cpp", jobs, 114, 8)


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 3)
