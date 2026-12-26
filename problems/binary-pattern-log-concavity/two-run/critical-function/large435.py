"""Unbounded p >= 180. Integer cones with weight at most 435."""
from newton_checks import unbounded


if __name__ == "__main__":
    unbounded(180, 435)
    print("PASS p>=180 integer cones at 435")
