"""Complement of the contact windows below weight 200, with raised target."""
import sys
from grid_checks import density_band

if __name__ == "__main__":
    jobs = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    density_band("two_entry_band.cpp", jobs, 48, 61, "70.125..200, raised target")
