// Midrange of the inversion parameter, lambda>=400. No upper bound on k.
// Assumptions: r e>=4, r e^2>=1/16, lambda<=10^4 k.
#define SINGLE_WEIGHT
#define RECOVERY_HIGH
#include "window_high.cpp"

static int bonus;
static I single_target(I){return -2*bonus;}
static I single_bound(Param& p){return sq(p.M)+2*bonus*p.V;}
static int extra=0;
static double low;
static double verify_box(I t,I e,int div=-1){
    try{
        Box b(350,350,t,e);
        b.v=I(0,hi(1./381288));b.c=1;b.sl=0;
        Param p(t,e,b.v,1,0);
        double u=e.h;
        I g0=I(999)/1000;
        I lam=(1-sq(I(u)))*sq(g0)/(4*sq(I(u)))/I(max(1e-18,p.eta.h));
        low=lam.l;
        bonus=low>=5000?32:0;
        lowr=max({240,extra,int(min(1.e8,(4/I(u)).l)),int(min(1.e8,(1/(16*sq(I(u)))).l)),
                  int(max(0.,min(1.e8,(lam/1.e4).l)))});
        if(u<=.001001 && (lowr<62000 || t.h>40 && lowr<1000000))return -3.;
        if(div<0 && lowr<1500 && t.h>=11 && t.l<34)
            div=bonus?(t.h>=19 && t.l<25 && e.h>=.60 && e.l<=.8?64:16):16;
        return test(b,div);
    }catch(Split&){return -2;}
}
static int maxdepth=28;
static void check_box(I t,I e,int depth=0){
    double b=verify_box(t,e);
    if(b>0){++pass;worst=min(worst,b);return;}
    if(depth>=maxdepth){
        std::cerr<<std::setprecision(15)<<"FAIL t "<<t.l<<" "<<t.h<<" e "<<e.l<<" "<<e.h<<" score "<<b<<" lowr "<<lowr<<" lambda "<<low<<" calls "<<calls<<std::endl;
        std::exit(1);
    }
    double w=std::max(.0125,std::min(.25,std::min(e.h,1-e.l)));
    if((t.h-t.l)*w>e.h-e.l){
        double a=(t.l+t.h)/2;
        check_box({t.l,a},e,depth+1);check_box({a,t.h},e,depth+1);
    }else{
        double a=(e.l+e.h)/2;
        check_box(t,{e.l,a},depth+1);check_box(t,{a,e.h},depth+1);
    }
}
int main(int argc,char**argv){
    static_assert(std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits==53);
    if(std::fegetround()!=FE_TONEAREST)return 2;
    largeH=false;freeVar=true;
    if(argc==1){
        double tl,th,el,eh;int d;
        while(std::cin>>tl>>th>>el>>eh>>d>>extra){
            dbg=d>0;
            double r=verify_box({tl,th},{el,eh},d);
            std::cout<<std::setprecision(12)<<" panel "<<tl<<" "<<th<<" "<<el<<" "<<eh<<" score "<<r<<" r "<<lowr<<" minlam "<<low<<std::endl;
        }
        return 0;
    }
    if(argc<3||argc>5)return 2;
    int a=std::atoi(argv[1]),b=std::atoi(argv[2]);
    if(argc>=4)maxdepth=std::atoi(argv[3]);
    if(argc==5)extra=std::atoi(argv[4]);
    if(a<0||b>128||a>=b)return 2;
    for(int i=a;i<b;i++){
        I t={i?double(i):lo(.35),double(i+1)};
        calls=pass=nodes=whole=0;worst=100;
        check_box(t,{0,.001});
        check_box(t,{.001,1});
        std::cout<<"panel "<<i<<" calls "<<calls<<" leaves "<<pass<<" worst "<<worst<<" nodes "<<nodes<<std::endl;
    }
}
