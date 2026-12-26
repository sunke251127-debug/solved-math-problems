"""k>=240 on the return band, all orientations and inverse lengths."""
import sys
from grid_checks import density_band

if __name__ == "__main__":
    density_band("two_band.cpp", int(sys.argv[1]) if len(sys.argv) > 1 else 3, 48, 61, "198..400")
