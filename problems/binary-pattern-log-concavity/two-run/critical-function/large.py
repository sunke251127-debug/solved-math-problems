"""Unbounded p >= 32. Integer cones with weight at most 35."""
from newton_checks import unbounded


if __name__ == "__main__":
    unbounded(32, 35, shifted=True)
