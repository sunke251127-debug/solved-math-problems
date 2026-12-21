"""Complement of the contact windows below weight 200, with raised target."""
import sys
from grid_checks import grid

if __name__ == "__main__":
    jobs = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    grid("two_entry_grid.cpp", jobs, 116, 2)
