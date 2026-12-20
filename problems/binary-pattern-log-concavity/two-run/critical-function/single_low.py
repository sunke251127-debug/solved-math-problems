"""Tensor Bernstein verification of the first four columns including support knots."""
import window_low as b
b.P=381288
b.Z=200
def main():
    total=0
    for k in range(1,5):
        for t in range(1,5):
            e=int(t<3)
            r=k+(t==1);s=k+(t==4)
            counts=[b.certify([b.bern(p) for p in b.rows(k,e,r,s,a)]) for a in range(1,3*r+4)]
            z=sum(i for i,j in counts)
            total+=z
            print('k, direction',k,t,'charts',len(counts),'boxes',z,'depth',max(j for i,j in counts),flush=True)
    print("PASS p>=381288, k<=4, all directions and 0<=lambda<=200, boxes",total)
if __name__=="__main__":main()
