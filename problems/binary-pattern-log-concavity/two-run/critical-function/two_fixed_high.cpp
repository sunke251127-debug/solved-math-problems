#define BRIDGE
// Same Gauss--Legendre rule as window_high.cpp, with target G>A(lambda).
#define SINGLE_WEIGHT
#include "window_high.cpp"

static I single_target(I z){
    return (I(1078700)-1353*z)/1000000;
}
static I single_derivative(I z){return -I(1353)/1000000;}
static I single_bound(Param& p){
    I A=single_target(p.z);
    I direct=sq(p.M)-A*p.V;
    if(direct.l>.4||p.far)return direct;
    I t=(p.t.l+p.t.h)*.5,z=(p.z.l+p.z.h)*.5;
    // The anchor must be inside every subbox after a split in v.
    I v=p.step.l;
    Param m(t,z,v,1,0);
    I Hv=I(1)/2+p.H*I(0,hi(1./6));
    I Om=-p.H*I(0,hi(1./6)),Ev=p.f*p.t*(Hv-1)/p.g;
    I Fv=(2*p.M*(1+p.e)+2*A*p.b*p.f)*p.t*Hv-A*(1+p.e)*p.t*Om+
          (-2*p.M*p.b-A*(p.W+sq(p.b)*(1-3*sq(p.e))))*Ev;
    I M2t=2*p.M*(p.M-p.V)/p.t;
    I Ft=A*p.Ft()+(1-A)*M2t;
    I Fz=(-2*p.M*p.b-A*(p.W+sq(p.b)*(1-3*sq(p.e))))*(-p.f/(2*p.z))
             -single_derivative(p.z)*p.V;
    return meet(direct,sq(m.M)-single_target(z)*m.V+(p.t-t)*Ft+(p.z-z)*Fz+(p.step-v)*Fv);
}
static I svi;
static double verify_box(I t,I z,int div=-1){
    try{
        Box b(350,350,t,z,t.l>=64);
        b.v=svi;b.c=1;b.sl=0;
        return test(b,div);
    }catch(Split&){return -2;}
}
static void solve(I t,I z,int depth=0){
    double score=verify_box(t,z);
    if(score<=0 && ((t.h-t.l)<.03 && (z.h-z.l)<.90))score=verify_box(t,z,128);
    if(score>0){++pass;worst=min(worst,score);return;}
    if(depth>47){
        std::cerr<<std::setprecision(16)<<"FAIL "<<t.l<<" "<<t.h<<" "<<z.l<<" "<<z.h<<" v "<<svi.l<<" "<<svi.h<<" "<<score<<std::endl;
        std::exit(2);
    }
    int axis=0;double d=(t.h-t.l)*55;
    if(z.h-z.l>d){axis=1;d=z.h-z.l;}
    if((svi.h-svi.l)*1200>d)axis=2;
    I save=svi;
    I &p=axis==0?t:axis==1?z:svi;
    double mid=(p.h+p.l)/2,h=p.h;
    p.h=mid;
    solve(t,z,depth+1);
    p.l=mid;p.h=h;
    solve(t,z,depth+1);
    svi=save;
}
int main(int argc,char**argv){
    static_assert(std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits==53);
    if(std::fegetround()!=FE_TONEAREST||argc!=3)return 2;
    lowr=124;largeH=freeVar=false;
    int l=std::atoi(argv[1]),h=std::atoi(argv[2]);
    if(l<28||l>=h||h>84)return 3;
    for(int i=l;i<h;++i){
        calls=nodes=pass=0;worst=100;
        svi=I(0,hi(1./200));
        solve(I(i*.25,(i+1)*.25),I(70,104));
        std::cout<<"PASS "<<i<<" leaves "<<pass<<" calls "<<calls<<" nodes "<<nodes<<" worst "<<worst<<std::endl;
    }
}
