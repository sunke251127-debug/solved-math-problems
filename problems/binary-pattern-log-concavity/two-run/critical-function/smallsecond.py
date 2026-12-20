"""The finite part of the single-crossing theorem."""
from second import certify
if __name__=='__main__':
    if not __debug__:raise SystemExit('use assertions')
    count=0
    for p in range(1,31):
        for m in range(4,33,2):
            if m<=p+1:continue
            v=certify(p,m)
            assert (v.lo>0)==(p>=2 or m<=10),(p,m)
            count+=1
    print('isolated small critical roots',count)
