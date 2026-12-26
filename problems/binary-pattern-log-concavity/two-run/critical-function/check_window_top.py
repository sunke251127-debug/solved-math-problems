"""The steepest finite contact regions in 251 <= p <= 2622."""
from fractions import Fraction
import sys

from check_window_peak import run_band


def top_limits(_p):
    return 96, 239, 27, Fraction(90, 100), 6


def main(jobs, lo=251, hi=2622):
    tasks = [(p, p, p) for p in range(hi, lo-1, -1)]
    run_band("top", jobs, lo, hi, tasks, top_limits)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    main(*map(int, sys.argv[1:] or ["3"]))
