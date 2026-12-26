// Strict violation witness at all k>=384 before the density test takes over.
#define SINGLE_SADDLE
#include "effective_saddle.cpp"
#undef SINGLE_SADDLE
int main(){
    static_assert(std::numeric_limits<double>::is_iec559&&std::numeric_limits<double>::digits==53);
    if(std::fegetround()!=FE_TONEAREST)return 2;
    using namespace saddle;
    double worst=-100;
    I t(lo(12.0109),hi(12.0111));
    for(int i=0;i<224;i++){
        I z=73+I(i,i+1)/32;
        Basis b(t,z);
        center(b,t,z);
        auto a=bounds(b,0,I(0,1),false);
        if(!(a.gap.f.h<-.0001)){
            std::cerr<<"FAIL "<<i<<" "<<a.gap.f.h<<std::endl;return 1;
        }
        worst=max(worst,a.gap.f.h);
    }
    std::cout<<"PASS k>=384 panels 224 G-Q upper "<<worst<<std::endl;
    return 0;
}
