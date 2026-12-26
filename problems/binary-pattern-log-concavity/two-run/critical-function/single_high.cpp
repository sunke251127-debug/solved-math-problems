// Same Gauss--Legendre rule as window_high.cpp, with target G>A(lambda).
#define SINGLE_WEIGHT
#include "window_high.cpp"

static I single_target(I z){
    I h=(z-120)/(z+120);
    return
#ifdef TWO_INTERVAL
        (1570-3*(z-200))/2000000+
#elif defined(TWO_ENTRY)
        I(81)/100000+
#endif
        (93055+h*(-21429+h*(4171+h*(-8118+h*3051))))/100000;
}
static I single_derivative(I z){
    I h=(z-120)/(z+120);
    return
#ifdef TWO_INTERVAL
        I(-3)/2000000+
#endif
        (-21429+h*(8342+h*(-24354+h*12204)))*240/sq(z+120)/100000;
}
static I single_bound(Param& p){
    I A=single_target(p.z);
    I direct=sq(p.M)-A*p.V;
    if(direct.l>.4||p.far)return direct;
    I t=(p.t.l+p.t.h)*.5,z=(p.z.l+p.z.h)*.5;
    Param m(t,z,p.step,1,0);
    I M2t=2*p.M*(p.M-p.V)/p.t;
    I Ft=A*p.Ft()+(1-A)*M2t;
    I Fz=(-2*p.M*p.b-A*(p.W+sq(p.b)*(1-3*sq(p.e))))*(-p.f/(2*p.z))
             -single_derivative(p.z)*p.V;
    return meet(direct,sq(m.M)-single_target(z)*m.V+(p.t-t)*Ft+(p.z-z)*Fz);
}
static double verify_box(I t,I z,int div=-1){
    try{
        Box b(350,350,t,z,t.l>=64);
        b.v=I(0,hi(1./381288));b.c=1;b.sl=0;
        return test(b,div);
    }catch(Split&){return -2;}
}
static void check_box(I t,I z,int depth=0){
    double b=verify_box(t,z);
    if(b>0){++pass;worst=min(worst,b);return;}
    if(depth>36){
        std::cerr<<std::setprecision(15)<<"FAIL t "<<t.l<<" "<<t.h<<" z "<<z.l<<" "<<z.h<<" score "<<b<<std::endl;
        std::exit(1);
    }
    if((t.h-t.l)*max(2.,z.h*.65)>z.h-z.l){
        double a=(t.l+t.h)/2;
        check_box({t.l,a},z,depth+1);check_box({a,t.h},z,depth+1);
    }else{
        double a=(z.l+z.h)/2;
        check_box(t,{z.l,a},depth+1);check_box(t,{a,z.h},depth+1);
    }
}
int main(int argc,char**argv){
    static_assert(std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits==53);
    if(std::fegetround()!=FE_TONEAREST)return 2;
    lowr=240;largeH=freeVar=false;
    if(argc==1){
        double tl,th,zl,zh;int d;
        while(std::cin>>tl>>th>>zl>>zh>>d){
            dbg=d>0;
            double r=verify_box({tl,th},{zl,zh},d);
            std::cout<<std::setprecision(12)<<" panel "<<tl<<" "<<th<<" "<<zl<<" "<<zh<<" score "<<r<<std::endl;
        }
        return 0;
    }
    if(argc!=3)return 2;
    int a=std::atoi(argv[1]),b=std::atoi(argv[2]);
    if(a<0||b>257||a>=b||a==1||b==1)return 2;
    for(int i=a;i<b;i++){
        I t={i?double(i)/4:lo(.35),double(i+1)/4};
        if(!i){t.h=.5;i=1;}
        if(i==256)t.h=200;
        calls=pass=nodes=whole=0;worst=100;
#ifdef TWO_INTERVAL
        check_box(t,{198,400});
#else
        check_box(t,{70.125,200});
#endif
        std::cout<<"panel "<<i<<" calls "<<calls<<" leaves "<<pass<<" worst "<<worst<<" nodes "<<nodes<<std::endl;
    }
}
