// Independent integer arithmetic for the continued fraction blocks of the third column.
// No library functions on reals. Portable to compilers supporting signed __int128.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using I=__int128;
using U=uint64_t;
using S64=int64_t;
constexpr I S=I(1)<<48;
I mag(I x){return x<0?-x:x;}
int main(int argc,char**argv) {
#ifdef NDEBUG
#error Compile with assertions
#endif
    assert(argc==2);
    ifstream in(argv[1],ios::binary);
    uint32_t n=0;
    S64 g=0;
    in.read((char*)&n,4);in.read((char*)&g,8);
    assert(in&&n>=70&&n<100000000&&-S<g&&g<0);
    vector<uint32_t> a(n);
    vector<U> b(n),tail(n+1);
    in.read((char*)a.data(),4ULL*n);in.read((char*)b.data(),8ULL*n);
    assert(in && in.peek()==EOF && a[0]==1);
    for(int i=n-1;i>=0;--i) {
        assert(a[i]>=1&&a[i]<(1U<<28)&&b[i]<S);
        tail[i]=S*S/(a[i]*S+tail[i+1]);
    }
    I rho=0;
    U tests=0,partial=0;
    U smallest=U(4*S);
    for(unsigned i=0;i+66<n;i++) {
        // rho = q_{i-1}/q_i. L = alpha_{i+1}+rho.
        if(i)rho=S*S/(a[i]*S+rho);
        I D=i%2?1:-1;
        I u=-D*(i?b[i-1]:0);
        I L=a[i+1]*S+tail[i+2]+rho;
        assert(S<=L && L<(I(1)<<77));
        partial+=a[i+1];
        for(int j=-1;j<=2;j++) {
            I v=D*b[i]+S*j;
            if(100*v< -31*S||100*v>131*S)continue;
            I x=u+rho*v/S;
            for(int l=-2;l<=int(a[i+1])+3;l++) {
                I X=x+S*l;
                if(X<S-12||X>L+20)continue;
                ++tests;
                I Y=X*S/L;
                I e=mag(X*(v-Y)+D*S*g);
                if(e<=64*(X+S)) {
                    cerr<<"near-integer not excluded at step "<<i<<" digit "<<a[i+1]
                        <<" offsets "<<j<<" "<<l<<endl;
                    return 1;
                }
                if(e<smallest*(X+S))smallest=U(e/(X+S));
            }
        }
    }
    cout<<"PASS "<<n-66<<" denominator blocks, sum of quotients "<<partial
        <<", integer candidates "<<tests<<", minimum guard units "<<smallest<<endl;
}
