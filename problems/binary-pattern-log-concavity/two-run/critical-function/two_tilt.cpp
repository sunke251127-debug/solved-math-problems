#define TIP_BODY
#include "window_high.cpp"
#undef TIP_BODY
// The shifted integral in 19-tilt.md, free e on a full interval.
namespace sm{
static void panel(int a,int b,I t,I e,int d=0){
    lowr=max(192,int(((e.h<=.073?I(36):I(14))/e.h).l));
    freeVar=true;
    double z=-1;
    try{
       Box box(a,b,t,e);
       z=test(box,8);
       if(z>0){++pass;worst=min(worst,z);return;}
    }catch(Split&){}
    if(d>=48){
        std::cerr<<std::setprecision(13)<<"ERR "<<a<<" "<<b<<" t "<<t.l<<" "<<t.h<<" e "<<e.l<<" "<<e.h<<" r "<<lowr<<" lb "<<z<<" nodes "<<nodes<<" pass "<<pass<<std::endl;
        exit(2);
    }
    double dx=t.h-t.l,dy=(e.h-e.l)*min(80.,3.+.6/e.h),dv=t.h*(1./a-1./b)*1.8;
    if(dv>=max(dx,dy)&&a<b){
        int c=(2*a*b)/(a+b);
        panel(a,c,t,e,d+1);panel(c+1,b,t,e,d+1);
    }else if(dx>=dy){
        double c=(t.l+t.h)*.5;
        panel(a,b,I(t.l,c),e,d+1);panel(a,b,I(c,t.h),e,d+1);
    }else{
        double c=(e.l+e.h)*.5;
        panel(a,b,t,I(e.l,c),d+1);panel(a,b,t,I(c,e.h),d+1);
    }
}
void cover(int a,int b,int i,int j){
    worst=1.e6;skip=calls=pass=nodes=whole=0;
    for(int k=i;k<j;k++){
        I t(max(.119,double(k)),k+1);
        panel(a,b,t,I(lo(.001),.073));
        panel(a,b,t,I(.073,1));
    }
    std::cout<<"PASS "<<a<<".."<<b<<" t "<<i<<" "<<j<<" leaves "<<pass<<" calls "<<calls<<" nodes "<<nodes<<" margin "<<worst<<std::endl;
}
}
int main(){
    static_assert(std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits==53);
    if(std::fegetround()!=FE_TONEAREST)return 3;
    for(int k=0;k<6;k++){
        if(k<4)sm::cover(2,2,k,k+1);
        sm::cover(3,24,k,k+1);
    }
}
