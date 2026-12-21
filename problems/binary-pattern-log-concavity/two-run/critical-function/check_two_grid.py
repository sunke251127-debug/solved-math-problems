"""Outer lengths in the weight band 198 through 400."""
import sys
from grid_checks import grid

if __name__ == "__main__":
    grid("two_grid.cpp", int(sys.argv[1]) if len(sys.argv) > 1 else 3, 116, 2)
