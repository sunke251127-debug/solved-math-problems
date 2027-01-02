"""Uniform column tail, including the region of minimum density."""
import sys
from grid_checks import density_band


def verify(jobs):
    density_band("recovery_band.cpp", jobs, 48, 61, "200..400")


if __name__ == "__main__":
    verify(int(sys.argv[1]) if len(sys.argv) > 1 else 3)
