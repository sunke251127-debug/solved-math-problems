"""Unbounded p >= 240. Integer cones with weight at most 841."""
from newton_checks import unbounded


if __name__ == "__main__":
    unbounded(240, 841)
    print("PASS p>=240 integer cones at 841")
