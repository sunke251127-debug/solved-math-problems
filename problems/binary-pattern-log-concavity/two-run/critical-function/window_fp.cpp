// Audit the exact set of input conversions and square roots in the row grids.
#include <iostream>
#include <cmath>
#include <cassert>
#include <limits>
#include <cfenv>
#include <algorithm>
#ifdef __FAST_MATH__
#error strict FP required
#endif
using namespace std;
using D=long double;
int main(){
    static_assert(numeric_limits<D>::digits>=64);
    static_assert(numeric_limits<D>::min_exponent<=-16381);
    static_assert(numeric_limits<D>::max_exponent>=16384);
    assert(fegetround()==FE_TONEAREST);
    volatile D u=1,h=0x1p-63L;
    assert(u+h!=u&&u-h!=u);
    int p,P,L,K,base,first,end,batch,deg;
    long long num,den;
    D cap,d1=0,d2=0;
    long long groups=0,nodes=0;
    while(cin>>p>>P>>L>>K>>base>>cap>>first>>end>>batch>>deg>>num>>den){
        ++groups;
        assert(0<num&&0<den&&num<(1LL<<58));
        assert(first==0&&batch==end&&base>=11);
        D e=fabsl(cap*den-num)/num;
        d1=max(d1,e);
        assert(e<=0x1p-57L);
        D q=1+1.L/base;
        for(int idx=-deg;idx<=end+deg;++idx){
            ++nodes;
            D z=cap;
            for(int j=0;j<idx;++j)z/=q;
            for(int j=0;j>idx;--j)z*=q;
            volatile D a=sqrtl(z);
            D f=fabsl(a*a-z)/z;
            d2=max(d2,f);
            assert(a>0 && f<=0x1p-57L);
        }
    }
    assert(cin.eof()&&groups&&nodes);
    cout<<"PASS scalar conversion and square root "<<groups<<" grids "<<nodes
        <<" nodes, maximum residuals "<<d1<<" "<<d2<<endl;
}
