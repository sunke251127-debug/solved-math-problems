"""Complete the contour bound for k>=240 outside 11.5<t<12.5."""
import sys
from grid_checks import far


def verify(jobs=4):
    far("effective_far.cpp", jobs)


if __name__ == "__main__":
    verify(int(sys.argv[1]) if len(sys.argv) > 1 else 4)
