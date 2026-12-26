"""Run the two-sided derivative test on every covered cell (08-integral.md)."""
import sys
from two_structure_lattice import main


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 2, negative=True)
