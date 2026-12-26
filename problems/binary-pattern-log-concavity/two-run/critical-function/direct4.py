"""Individual short rows for p=4."""
from smooth95 import configure, start, single, derivative

def check(first,last):
    configure()
    r0=start(4)
    for l in range(2):derivative(4,1,l,1,1)
    for i in range(first,last):
        count=0
        for e in (0,1):
            if not e and i>=98:continue
            count+=single(4,i,e,max(r0-1,i),1,1,i>=r0-1)
        print(i,count,flush=True)

if __name__=='__main__':
    from sys import argv
    if not __debug__:raise SystemExit('use assertions')
    check(*map(int,argv[1:])) if len(argv)>1 else check(2,126)
