"""The right-hand half-line after the column 118 obstruction."""
from medium_right import make, check
if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    check(*make(118),column=118)
