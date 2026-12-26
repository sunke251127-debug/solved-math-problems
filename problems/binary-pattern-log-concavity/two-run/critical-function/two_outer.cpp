// Four finite-center bounds, see 22-integral.md.
#define SINGLE_WEIGHT
#define RECOVERY_HIGH
#define OUTER_BAND
#define UNSHIFTED
#include "window_high.cpp"

static double target,lamlo,zlo;
static I single_target(I){return target;}
static I single_bound(Param& p){
    I A=target;
    I f=sq(p.M)-A*p.V;
    if(A.l<0||f.l>.7||p.b.l<=0)return f;
    I t=p.t,e=p.e, v=p.step;
    I u=(t.l+t.h)*.5,w=(e.l+e.h)*.5;
    Param m(u,w,v.l,1,0), b(t,e,v.l,1,0);
    // Monotonicity in H, then differentiation with t and e independent.
    I F_e=-2*b.M*b.b-A*(b.W+sq(b.b)*(1-3*sq(e)));
    I Gp=(b.G-b.omega)/t, ap=(b.alpha-b.eta)/t;
    I op=b.omega*(2+b.H-2*b.G)/t, ep=b.eta*(2-t-2*b.alpha)/t;
    I bp=I(.5)-Gp+ap;
    I F_t=2*b.M*(Gp+.5-e*bp)-A*(op+e*(op-ep)+2*b.b*bp*b.f);
    I g=sq(m.M)-A*m.V+F_t*(t-u)+F_e*(e-w);
    return {max(f.l,g.l),f.h};
}
static double bound(double z){
    if(z<1180000)return 1;
    // Only the choice of a trial mode and tilt depends on the logarithm.
    double l=std::log(z);
    int p=max(55,int(.239*l*l+.5*l+1));
    double s=l+.05-.080*(l-14)+.00065*(l-14)*(l-14);
    if(!(p>=55&&p<=10000&&s>=12&&s<100))return 1;
    Param y(I(s),.85,1/I(p),1,0);
    if(y.b.l<=0)return 1;
    I e=1/rt(1+4*I(z)*y.eta/sq(p*y.g));
    I M=y.G*(1+e)+y.t/2*(1-e)-y.alpha*e;
    I D=sq(M)/(y.omega+e*y.W+sq(y.b)*e*(1-sq(e)));
    return min(1.,D.h);
}
#ifndef SMALL_MODES
static int mode=0;
static int extra=0;
static double call(int a,int b,I t,I e,int div=-1){
    Box box(a,b,t,e);
    Param p(t,e,box.v,1,0);
    if((p.b*e).h<1)return 100;
    I C=sq(p.g)/I(max(1e-42,(4*p.eta).l),max(1e-41,(4*p.eta).h));
    lamlo=max(50.,(C*(1-sq(I(e.h)))/sq(I(e.h))).l);
    zlo=(I(lamlo)*a*a).l;
    if(a>=34){
        zlo=max(zlo,1150000.);
        lamlo=max(lamlo,(I(zlo)/(b*b)).l);
    }
    if(e.l>0){
        I up=C*(1-sq(I(e.l)))/sq(I(e.l));
        if(up.h<lamlo||(up*b*b).h<zlo)return 100;
        if(a>=34&&e.l>=.81001&&e.h<=.96499&&(up*b*b).h<=20000000)return 100;
    }
    lowr=max({extra,192,int(min(1e8,(rt(I(lamlo))*(mode>=2?I(1)/10:mode?I(2):I(6))).l))});
    target=mode==2?-80:mode==1?0:bound(min(1e25,zlo));
    if(div<0&&mode>0&&mode<=2)div=lowr<800&&t.h>=14?16:lowr<2500?8:4;
    if(div<0&&mode==3)div=lowr>=10000?2:8;
    return test(box,div);
}
static void panel(int a,int b,I t,I e,int d=0){
    double z=-100;
    try{
        z=call(a,b,t,e);
        if(z==100){++skip;return;}
        if(z<=0&&d>14&&lowr<10000)z=call(a,b,t,e,64);
        if(z>0){++pass;worst=min(worst,z);return;}
    }catch(Split&){}
    if(d>=60){
        std::cerr<<std::setprecision(13)<<"ERR "<<a<<" "<<b<<" t "<<t.l<<" "<<t.h<<" e "<<e.l<<" "<<e.h<<" mode "<<mode<<" r "<<lowr<<" z "<<zlo<<" target "<<target<<" lb "<<z<<" nodes "<<nodes<<" pass "<<pass<<std::endl;exit(2);
    }
    double dx=t.h-t.l,dy=(e.h-e.l)*min(150.,min(120.,1/max(.0001,1-e.l))+5.+.6/e.h),dv=(double(b)/a-1)*max(2.,t.h*.09);
    if(dv>=max(dx,dy)&&a<b){
        int c=2*a*b/(a+b);
        panel(a,c,t,e,d+1);panel(c+1,b,t,e,d+1);
    }else if(dx>=dy){
        double c=(t.l+t.h)*.5;
        panel(a,b,I(t.l,c),e,d+1);panel(a,b,I(c,t.h),e,d+1);
    }else{
        double c=(e.l+e.h)*.5;
        panel(a,b,t,I(e.l,c),d+1);panel(a,b,t,I(c,e.h),d+1);
    }
}
int main(int argc,char**argv){
   freeVar=true;
   static_assert(std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits==53);
   if(std::fegetround()!=FE_TONEAREST||argc!=6)return 1;
   int a=atoi(argv[1]),b=atoi(argv[2]),l=atoi(argv[3]),h=atoi(argv[4]);
   mode=atoi(argv[5]);
   if(a<25||a>b||b>54||l<6||h>64||l>=h||mode<0||mode>3)return 2;
   for(int i=l;i<h;i++){
       pass=calls=skip=nodes=whole=0;worst=1e6;
       largeH=i>=50;
       extra=largeH?1600:192;
       panel(a,b,I(i,i+1),I(.015,.81001));
       panel(a,b,I(i,i+1),I(.81001,.96499));
       panel(a,b,I(i,i+1),I(.96499,1));
       std::cout<<"PASS "<<a<<" "<<b<<" t "<<i<<" mode "<<mode<<" leaves "<<pass<<" calls "<<calls<<" skip "<<skip<<" nodes "<<nodes<<" margin "<<worst<<std::endl;
   }
}
#endif
