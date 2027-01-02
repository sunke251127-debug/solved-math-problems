#define GREATER_T
#include "two_shallow.hpp"
namespace shallow {
using namespace std;
constexpr int fr=16;
constexpr double noise=.0001;
static int attempts,passes,byp;
static double margin=1;
static int diagnostics=0;
double test(const Param&p){
    feclearexcept(FE_ALL_EXCEPT);
    Total total[4]={};++attempts;
    for(int h=0;h<15*fr;h++){
        Knot w(p,I(2*h+1)/(2*fr));
        for(int j=0;j<4;j++)total[j].add(w,j);
    }
    double val=1;
    for(int j=0;j<4;j++){
        Result a(p,j,total[j],I(1)/fr,I(noise),diagnostics);
        double x=a.gap.x.x.l,y=a.even.x.l;
        check(isfinite(x)&&isfinite(y));
        val=min(val,min(x,y));
        if(val<0&&!diagnostics)return val;
    }
    check(!fetestexcept(FE_INVALID|FE_OVERFLOW|FE_DIVBYZERO));
    return val;
}
void cover(int mode,I t,I a,I x,int dep=0){
    if(t.l>=6){
        I lo=I(t.l)/mode;
        I f=I(.996)*(ex(I(t.l)/2)-eminus(I(t.l)/2))/(mode*(ex(lo)-1));
        a.l=max(a.l,f.l);
    }
    if(a.l>.081)x.h=min(x.h,(I(.080001)/(I(a.l)-I(.080001))).h);
    if(x.l>0)a.h=min(a.h,(I(.080001)*(1+I(x.l))/x.l).h);
    if(a.l>a.h||x.l>x.h){++byp;return;}
    double score=-99;
    double du=(x.h-x.l)/.0015;
    double da=(a.h-a.l)/min(3.,.3*(1+a.l));
    if(a.h<=1.55)da=(a.h-a.l)/.5;
    double tl=max(t.l,.15);
    double dv=(t.h-t.l)/min(.35,.05*(1+tl));
    double c=max(dv,max(da,du));
    if(c<=3){
       try{
           Param p(mode,t,a,x);
           score=test(p);
       }catch(Split&){}
       if(score>0){
           ++passes;margin=min(margin,score);
           return;
       }
    }
    if(dep>=55){
         cerr<<setprecision(14)<<"FAIL "<<mode<<" "<<t<<a<<x<<" "<<score<<" "<<passes<<" "<<attempts<<"\n";
         diagnostics=1;
         try{test(Param(mode,t,a,x));}catch(Split&){cerr<<"split\n";}
         exit(2);
    }
    I *b=du>=max(dv,da)?&x:(da>=dv?&a:&t);
    double m=(b->l+b->h)*.5,g=b->h;
    b->h=m;cover(mode,t,a,x,dep+1);b->l=m;b->h=g;cover(mode,t,a,x,dep+1);
}
int go(int argc,char**argv){
    static_assert(numeric_limits<double>::is_iec559 && numeric_limits<double>::digits==53);
    if(argc!=2||fegetround()!=FE_TONEAREST)return 3;
    int p=atoi(argv[1]);
    if(p<4||p>24)return 3;
    I x(0,(I(1)/192).h);
    for(int j=6;j<min(2*p,16);j++)cover(p,I(j,j+1),I(1,40),x);
    cout<<"PASS p "<<p<<" leaves "<<passes<<" attempts "<<attempts
        <<" margin "<<setprecision(7)<<margin<<endl;
    return 0;
}
}
int main(int argc,char**argv){return shallow::go(argc,argv);}
