"""Rebuild the local certificates from the finite rows. No cached jets are read."""
from medium_jet import make
from medium_shape import shape
from medium_curves import test
from medium_order import check
import sys
if __name__=="__main__":
    check()
    for k in (map(int,sys.argv[1:]) if len(sys.argv)>1 else (114,116,118)):
        assert k in (114,116,118)
        data=make(k)
        shape(k,*data)
        test(k,*data)
        print("PASS tilted convexity, slope, enclosures for",k,flush=True)
