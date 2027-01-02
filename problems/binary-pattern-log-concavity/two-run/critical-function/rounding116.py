"""Supplementary proof of a single choice for the second large-P threshold."""
from rounding_charts import curves,envelope
from floor100 import high
if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    envelope(*curves(116),116)
    high(116,100)
    print("PASS the other branch: unique corrected ceiling through 10^100")
