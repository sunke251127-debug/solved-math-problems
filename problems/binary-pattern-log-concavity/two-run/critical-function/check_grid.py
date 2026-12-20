"""Compile and run every limiting envelope box for 1<=k<=239, in all directions."""
import sys
from grid_checks import grid


def main(jobs=3):
    grid("envelope_grid.cpp", jobs, 1, 8)


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 3)
