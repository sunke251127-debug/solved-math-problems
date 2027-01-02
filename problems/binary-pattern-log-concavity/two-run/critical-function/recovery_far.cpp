// t>=128, H<=1 and lambda<=exp(0.4 t). Collapse t, keep H.
// Use original target R < (k+1)/(k+2).
#define SINGLE_WEIGHT
#include "window_high.cpp"
static I single_target(I){return 1;}
static I single_bound(Param& p){return p.F();}
static void verify(I h,int dep=0){
    bool ok=false;
    try{
        Box b(350,350,128,1,true);
        b.v=h/128;b.c=1;b.sl=0;
        double score=test(b,32);
        if(score>0){++pass;worst=min(worst,score);ok=true;}
    }catch(Split&){}
    if(ok)return;
    if(dep>=25){
        std::cerr<<"FAIL "<<h.l<<" "<<h.h<<std::endl;std::exit(1);
    }
    double m=(h.l+h.h)*.5;
    verify({h.l,m},dep+1);verify({m,h.h},dep+1);
}
int main(){
    static_assert(std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits==53);
    if(std::fegetround()!=FE_TONEAREST)return 2;
    lowr=240;largeH=freeVar=false;
    verify(I(0,1));
    std::cout<<"PASS far calls "<<calls<<" leaves "<<pass<<" nodes "<<nodes<<" worst "<<worst<<std::endl;
}
