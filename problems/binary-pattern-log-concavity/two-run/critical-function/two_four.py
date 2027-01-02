"""Half-circle integrals in 25-four.md for d >= 2."""
import sys
from two_cone import main

if __name__=="__main__":
    if not __debug__: raise SystemExit("requires assertions")
    main(int(sys.argv[1]) if len(sys.argv)>1 else 2, (4,))
