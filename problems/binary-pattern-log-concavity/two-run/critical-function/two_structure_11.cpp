// Finite row proof for 11-integral.md, 34<=r<=124, p>=55, 3.5<=t<=36.
namespace lattice_test {
constexpr int pmin=55;
}
#define TWO_STRUCTURE_SMALL_ROWS
#include "two_structure_lattice.hpp"
#undef TWO_STRUCTURE_SMALL_ROWS

namespace lattice_test {
double evaluate(Param& p){
    I step=I(10)/100/rt(p.V.h);
    I tx=I(p.t.l)*p.q.l;
    bool fixed=tx.l>0 && (p.t*p.q).h<tx.l*1.2;
    I st=step;
    if(fixed)step=tx*step/(p.t*p.q);
    int n=int(26.5/step.l)+1;
    if(((n+.5)*step*p.q).h>4.65){fixed=false;step=st;n=int(26.5/step.l)+1;}
    check(step.l>0&&(n*step).l>=26.5&&(step*1.21).l>=st.h&&((n+.5)*step*p.q).h<4.65);
    M3 a{},moments{};
    // At zero, bound the secondary root at the actual row and e.
    I zz=aminus(2*p.e*(p.fr-1));
    for(auto &m:a){m=err(zz/2,.04*zz,p.rootr);m[0]=m[0]+.5;}
    for(int j=1;j<=n;j++){
        // Logarithm lower bound from 2*atanh(x/(2+x)).
        if(j>=36&&j+3<=n){
            int len=min(j/7,n-j);
            I hx=I(j,j+len)*step,Y=hx*p.q,W=sq(Y);
            I k0(max(.38,(p.omega*sq(1-sq(p.H*Y)/24)).l));
            I z0=k0*W, z=sq(z0/(2+z0)), x0=I(1)/13;
            for(int k=11;k>=1;k-=2)x0=I(1)/k+z*x0;
            x0=x0*k0/(2+z0)+p.e*(k0-p.eta)/(2*(1+z0));
            I ex=x0*sq(hx)*(1-2/p.fr);
            if(ex.l>15){
                I u=4*sq(p.rootr)*aminus(ex);
                I v=(.6*sq(hx)+2*Y+.08)*u;
                if(u.h<1e-7&&(!p.need||v.h<2e-6)){
                    I ds=(len+1)*u;
                    for(auto& row:a)for(int i=0;i<3;++i){
                        row[i]=row[i]+sym(ds.h);
                        if(p.need)row[i+3]=row[i+3]+sym(((len+1)*v).h);
                    }
                    if(p.need)for(auto& row:moments)for(int i=0;i<3;++i){
                        row[i]=row[i]+sym((hx*ds).h);row[i+3]=row[i+3]+sym((sq(hx)*ds).h);
                    }
                    j+=len; continue;
                }
            }
        }
        Context c(p,j*step,fixed?tx*st*j:I(0));
        M3 out,mo;c.compute(out,mo);
        for(int i=0;i<3;++i){a[i]=sum(a[i],out[i]);moments[i]=sum(moments[i],mo[i]);}
    }
    double result=1;
    for (int m=0;m<3;m++){
        // All ratios are unchanged by the common scale st / step.
        Six b;for(int i=0;i<6;i++)b[i]=a[m][i]*st+sym(2e-6);
        if(b[0].l<=0)return -100;
        I c=b[1]/b[0];
        const double cap=(I(51)/100).h;
        if(c.l>cap){result=min(result,c.l-cap);continue;}
        c.h=min(c.h,cap);
        I s=b[2]/b[0],dt=(b[4]-c*b[3])/b[0],ds=(b[5]-s*b[3])/b[0];
        I k=m==0?I(1):1+p.x;
        I g=k*(2*c-p.x*sq(c)+sq(s)),gt=2*k*((1-p.x*c)*dt+s*ds);
        if((p.t.h<=8 || p.t.l>=20)&&p.need){
            result=min(result,(g-I(1)).l);continue;
        }
        // This check does not use either neighboring length.
        bool high=(5*sq(p.x)*p.mu*sq(p.g)).l>(2*p.nu*p.eta).h;
        bool big=(88*p.x).l<=1;
        double positivity=(g+(high&&!big?I(2):I(0))).l;
        if(positivity<=0)return -10;
        result=min(result,positivity);
        if(!p.need)continue;
        // Signed quadrature for the first two phase derivatives, including all shifts.
        Six w;for(int i=0;i<6;i++)w[i]=moments[m][i]*st+sym(2e-6);
        I stepA=sym((p.H*p.q).h);
        I i0=b[0]+stepA*w[0];
        if(i0.l<=0)return -100;
        I zc=(b[1]+stepA*w[1])/i0,zs=(b[2]+stepA*w[2])/i0;
        I c1=(w[1]-zc*w[0])/i0,s1=(w[2]-zs*w[0])/i0;
        I c2=(w[4]-zc*w[3]-2*c1*w[0])/i0,s2=(w[5]-zs*w[3]-2*s1*w[0])/i0;
        I curvature=2*k*((1-p.x*zc)*c2-p.x*sq(c1)+sq(s1)+zs*s2);
        curvature=I(max(0.,curvature.h));
        // Uniform one-sided derivative implications.
        I error=curvature/pmin;
        error.h=min(error.h,(curvature*(p.omega+p.e*(p.omega-p.eta))*p.H/(2*p.t)).h);
        error.l=0;
        I rate=2*p.b/p.t;
        double lower=(gt-error+13*rate/50).l;
        double upper=(-gt-error-rate/40).l;
        result=min(result,max((g-I(1)).l,min(lower,upper)));
    }
    return result;
}
}

using continuous_test::operator<<;
using lattice_test::rmin;
long long attempts=0,leaves=0,discard=0;
double minscore=1;
void cover(I t,I e,I q,I v=I(0,1),int depth=0){
    // For q bounded away from zero retain only integral row indices.
    if(q.l>=.02){
        I range=1/sq(q); double r0=max(double(rmin),ceil(range.l)),r1=min(124.,floor(range.h));
        if(r0>r1){ ++discard; return; }
        q=meet(q,1/rt(I(r0,r1)));
    }
    // Retain only integral p when 55/p is sufficiently far from zero.
    if(v.l>.1){
        I range=I(lattice_test::pmin)/v;
        double p0=max(double(lattice_test::pmin),ceil(range.l)),p1=floor(range.h);
        if(p0>p1){++discard;return;}
        v=meet(v,I(lattice_test::pmin)/I(p0,p1));
    }
    lattice_test::Param p(t,e,q,v);
    if((e*p.b).h<1||
       (sq(p.x)*p.mu).l>p.lim.h||p.x.l>(I(1)/rmin).h){++discard;return;}
    double dt=(t.h-t.l)/(.04*t.h);
    double de=(e.h-e.l)/min(.045,(1.04-e.h)*.23);
    double dq=(q.h-q.l)/max(.006,.09*q.l);
    if(t.h<=9) {dt*=.65;de*=.7;dq*=.7;}
    if(e.h>.92 && e.l<.999 && q.h>.05){dq*=1.2;de*=3.5;dt*=.65;}
    if(e.l>.999) {dt*=.3;dq*=.55;}
    double dv=.05*t.h*(v.h-v.l);
    double score=-1;double scale=max(max(dt,de),dq);
    if(scale<=1.5 || (t.l>=30&&scale<=2.5)){
        ++attempts;
        try{score=lattice_test::evaluate(p);}catch(Split&){}
        if(score>0){minscore=min(minscore,score); ++leaves; return;}
    }
    if(depth>=65){
        std::cerr<<std::setprecision(15)<<"failed "<<t<<e<<q<<v<<" score "<<score<<" leaves "<<leaves<<" attempts "<<attempts<<"\n";
        exit(2);
    }
    I *a=&t;
    if(dv>=scale)a=&v;
    else if(de>=max(dt,dq))a=&e;
    else if(dq>dt)a=&q;
    double m=(a->l+a->h)*.5,z=a->h;
    a->h=m;cover(t,e,q,v,depth+1);
    a->l=m;a->h=z;cover(t,e,q,v,depth+1);
}
int main(int argc,char**argv){
    static_assert(std::numeric_limits<double>::is_iec559 &&
                  std::numeric_limits<double>::digits==53);
    if(std::fegetround()!=FE_TONEAREST || argc!=5) return 2;
    int l=std::atoi(argv[1]),u=std::atoi(argv[2]);
    if(l<3 || u>36 || u<=l || (l<8 && u>8) || (l<20 && u>20))return 3;
    int a=std::atoi(argv[3]),b=std::atoi(argv[4]);
    if(a<34||b>124||a>b)return 4;
    cover(I(l==3?3.5:l,u),I(0,1),1/rt(I(a,b)));
    std::cout<<std::setprecision(9)<<"PASS "<<(l==3?3.5:l)<<" "<<u<<" r "<<a<<" "<<b<<" leaves "<<leaves
             <<" attempts "<<attempts<<" skip "<<discard<<" margin "<<minscore<<"\n";
}
