// Fixed z,e and stationary-length estimate, 21-compare.md.
#define INNER_BAND
#include "two_curve_series.hpp"
namespace box{
struct Fit{
    const Data& d;
    Series PH,PT,PE;
    long long cells=0,discard=0,attempt=0;
    int dir,group;
    Fit(const Data&a,int n):d(a),PH(d,n,0,-1,.00004),PT(d,n,1,-1,.000018),PE(d,n,3,-1,.0003),dir(n){

    }
    void cover(I t,I v,I e,I Q,int side,int depth=0){
        I H=t*v, g=H*eminus(H)/(1-eminus(H)),G=H+g,J=(G-1)/H;
        I exp=eminus(t),alpha=t*exp/(1-exp),eta=alpha*(t+alpha);
        I z=(1-sq(e))*sq(g)/(4*sq(e)*eta*sq(v));
        if(z.h<1150000||z.l>20000000){++discard;return;}
        I f=e*(1-sq(e)),b=t/2-G+alpha;
        if(t.l>13&&H.h>.62) {
            if(H.l>.62){++discard;return;}
        }
        I B=0,V=0;
        double dt=t.h-t.l,dv=(v.h-v.l)*260,de=(e.h-e.l)*100,dq=(Q.h-Q.l)*150;
        double mx=max(max(dt,dv),max(de,dq));
        if(mx<1.5){
            ++attempt;
            Tval var(d,H,t,Q,e);
            I h=PH(var),r=PT(var),s=PE(var),w=r+v*h;
            B=w+b*f/t*s;
            bool yes=side<0?B.h<0:side>0?B.l>0:(B.h<0||B.l>0);
            if(!side&&!yes){
                I h1=1/v+t*J;
                V=meet(t*h-f*h1*s,t*h+t/b*h1*w);
                I req=group?I(3)/100:-I(46)/1000+750*(v-I(1)/55);
                if(V.l>req.h)yes=true;
            }
            if(yes){++cells;return;}
        }
        if(depth>=72){
            std::cerr<<std::setprecision(17)<<"ERR dir "<<dir<<" side "<<side<<" t "<<t<<" v "<<v<<" e "<<e<<" Q "<<Q<<" B "<<B<<" V "<<V<<" z "<<z<<" pass "<<cells<<" attempt "<<attempt<<std::endl;
            exit(3);
        }
        I *a=&t;
        if(mx==dv)a=&v;else if(mx==de)a=&e;else if(mx==dq)a=&Q;
        double m=(a->l+a->h)*.5,k=a->h;
        a->h=m;cover(t,v,e,Q,side,depth+1);
        a->l=m;a->h=k;cover(t,v,e,Q,side,depth+1);
    }
    void run(int g,bool narrow){
       group=g;
       int p[]={55,54,49,34};
       I v=I(1)/I(p[g+1],p[g]);
       for(int side:{-1,0,1}){
          if(narrow!=(side==0))continue;
          cells=discard=attempt=0;
          I e=(side<0?I(810,850):side>0?I(890,965):I(850,890))/1000;
          cover(I(d.l,d.u)/100,v,e,I(0,1)/192,side);
          std::cout<<"PASS dir "<<dir<<" g "<<g<<" side "<<side<<" cells "<<cells<<" discard "<<discard<<" attempts "<<attempt<<std::endl;
       }
    }
};
}
int main(int argc,char**argv){
    static_assert(std::numeric_limits<double>::is_iec559 &&
                  std::numeric_limits<double>::digits==53 &&
                  std::numeric_limits<box::F>::digits==64);
    if(std::fegetround()!=FE_TONEAREST || argc!=3)return 2;
    int i=std::atoi(argv[2]);
    if(i<0||i>=4)return 3;
    int l=1300+200*i;
    auto d=box::original(argv[1]);
    std::feclearexcept(FE_ALL_EXCEPT);
    for(bool narrow:{false,true}){
       box::Data data(d,l,l+200,narrow);
       for(int j=0;j<4;j++){
          box::Fit a(data,j);
          for(int g=0;g<3;g++)a.run(g,narrow);
       }
    }
    return std::fetestexcept(FE_INVALID|FE_OVERFLOW|FE_DIVBYZERO)?4:0;
}
