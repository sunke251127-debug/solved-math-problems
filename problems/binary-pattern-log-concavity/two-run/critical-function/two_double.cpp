#include "two_double.hpp"
namespace shallow {
namespace edge2 {
constexpr int fr=12;
constexpr double prec=.00002;
static int pass,attempt;
static double worst;
double test(const Param&p,bool show=false){
    ++attempt;
    Total T[4]={};
    for(int n=0;n<12*fr;++n){
        Knot k(p,I(2*n+1)/(2*fr));
        for(int j=0;j<4;j++)T[j].add(k,j,p.main);
    }
    double v=1;
    for(int j=0;j<4;j++){
        if(p.main){
            I A=T[j].jp.x.x/fr+sym(prec),B=T[j].C.x.x/fr+sym(prec);
            double s=min(A.l,(B-X*A/2-.001).l);
            if(show)cerr<<"j "<<j<<" A "<<A<<" B "<<B<<" v "<<s<<"\n";
            v=min(v,s);
        }else{
            Result R(p,j,T[j],I(1)/fr,I(prec),show);
            if(show)cerr<<"j "<<j<<" odd "<<R.gap.x<<" even "<<R.even<<" slope "<<R.slope<<"\n";
            v=min({v,R.gap.x.x.l,R.even.x.l,R.slope.x.l});
        }
    }
    check(!fetestexcept(FE_INVALID|FE_OVERFLOW|FE_DIVBYZERO));
    return v;
}
void cover(I x,I z,I u0,bool pure,int dep=0){
    if(x.l>0)u0.h=min(u0.h,(I(1)/192/x.l).h);
    if(u0.l>0)x.h=min(x.h,(I(1)/192/u0.l).h);
    if(u0.l>u0.h||x.l>x.h)return;
    if(!pure){
       I v=I(x.l)*u0.l;
       if(v.l>0)z.h=min(z.h,(I(.08)*(1+v)/v).h);
       if(z.l>z.h)return;
    }
    double a=(x.h-x.l)*60,b=(u0.h-u0.l)*100,c=(z.h-z.l)/(pure?.1:min(5.,(z.l+.25)/2));
    double s=-100;
    if(max({a,b,c})<=5){
        try{
            feclearexcept(FE_ALL_EXCEPT);
            Param p(x,z,u0,pure);
            s=test(p);
            if(s>0){++pass;worst=min(worst,s);return;}
        }catch(Split&){}
    }
    if(dep>55){
        cerr<<setprecision(12)<<"ERR "<<x<<z<<u0<<" s "<<s<<" pass "<<pass<<" attempt "<<attempt<<"\n";
        try{test(Param(x,z,u0,pure),true);}catch(Split&){cerr<<"split\n";}
        exit(2);
    }
    I *k=a>=max(b,c)?&x:(b>=c?&u0:&z);
    double h=k->h,m=(k->l+k->h)/2;
    k->h=m;cover(x,z,u0,pure,dep+1);k->l=m;k->h=h;cover(x,z,u0,pure,dep+1);
}
void drive(int g){
    attempt=pass=0;worst=1;
    bool pure=!g;
    I yy[]={I(0,1),I(1.5625,2),I(2,4),I(4,10),I(10,40)};
    cover(I(0,hi(.136)),yy[g],I(0,1./16),pure);
    cout<<"PASS g "<<g<<" pass "<<pass<<" calls "<<attempt<<" margin "<<worst<<endl;
}
}
}
int main(){
    static_assert(std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits==53);
    if(std::fegetround()!=FE_TONEAREST)return 3;
    for(int i=0;i<5;++i)shallow::edge2::drive(i);
}
