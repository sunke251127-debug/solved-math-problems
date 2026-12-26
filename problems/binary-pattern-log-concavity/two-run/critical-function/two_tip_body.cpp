#define TIP_BODY
#include "window_high.cpp"
#undef TIP_BODY
// Split the ordinary and enlarged-H covers at H=2.
namespace tip {
int floor_r(int p){
    if(p>=34)return 1000000;
    if(p>=25)return 100000;
    if(p>=15)return 30000;
    if(p>=10)return 9000;
    if(p>=8)return 4000;
    return 352;
}
static void panel(int p,I t,I z,int depth=0){
    Box box(p,p,t,z,t.l>=64);
    Param h(t,z,box.v,box.c,0,box.far);
    int r1=floor_r(p);
    // Independent e for the low-t panels. Otherwise z is the fraction of the cap.
    if(freeVar){
        I a=4*box.c*h.eta/sq(h.g);
        if(z.h<(1/rt(1+a)).l){++skip;return;}
        I minz=(1/sq(I(z.h))-1)/a*1187500;
        lowr=max(r1,int(min(1100000.,max(0.,(minz*200/203).l))));
    }else lowr=max(r1,int(max(0.,(I(z.l)*1187500*200/203).l)));
    double val=-100;
    try{
        val=test(box,-1);
        if(val>0){++pass;worst=min(worst,val);return;}
    }catch(Split&){}
    if(depth>45){
        std::cerr<<std::setprecision(14)<<"FAIL p "<<p<<" mode "<<freeVar<<" r "<<lowr<<" t "<<t.l<<" "<<t.h<<" z "<<z.l<<" "<<z.h<<" e "<<h.e.l<<" "<<h.e.h<<" value "<<val<<" calls "<<calls<<" leaves "<<pass<<" nodes "<<nodes<<std::endl;std::exit(2);
    }
    double dt=t.h-t.l,dz=z.h-z.l;
    if(freeVar)dz*=4.;
    else dz*=min(50.,(1-h.e.l)*4/(z.h+.0000001));
    if(dt>=dz){
        double a=(t.l+t.h)*.5;
        panel(p,I(t.l,a),z,depth+1);
        panel(p,I(a,t.h),z,depth+1);
    }else {
        double a=(z.l+z.h)*.5;
        panel(p,t,I(z.l,a),depth+1);
        panel(p,t,I(a,z.h),depth+1);
    }
}
static void coverp(int p,int a,int b){
    cap[p]=I(1187500)/(p*p);
    worst=1.e6;skip=calls=pass=nodes=whole=0;
    for(int i=a;i<b;++i){
        largeH=i>=2*p;uH=largeH?4:2;
        freeVar=(p<=9||i<10);
        I t(max(.125,double(i)),i+1);
        panel(p,t,I(freeVar?lo(.001):0.,1.));
    }
    std::cout<<"PASS "<<p<<" t "<<a<<" "<<b<<" leaves "<<pass<<" calls "<<calls<<" nodes "<<nodes<<" skip "<<skip<<" margin "<<worst<<std::endl;
}
}
int main(int argc,char** argv){
    static_assert(std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits==53);
    if(std::fegetround()!=FE_TONEAREST||argc!=4)return 2;
    int p=std::atoi(argv[1]),a=std::atoi(argv[2]),b=std::atoi(argv[3]);
    if(p<4||p>54||a<0||b>4*p||b>108||a>=b)return 3;
    tip::coverp(p,a,b);
}
