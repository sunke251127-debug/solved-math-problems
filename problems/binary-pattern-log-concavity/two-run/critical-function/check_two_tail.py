"""Unbounded weight band of the return proof for K=116 through 123."""
import sys
from check_recovery_finite import main

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 3, "two_tail.cpp", 116)
