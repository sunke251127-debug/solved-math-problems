// Short contacts, p>=55, k>=88, 70<=lambda<=810, G=D>0.92.
// Analytic ingredients in 10-integral.md and 11-integral.md.
namespace lattice_test { constexpr int pmin=55,earlyT=20; }
#if LOW
#define TWO_STRUCTURE_SMALL_ROWS
#endif
#include "two_structure_lattice.hpp"
namespace lattice_test{
double cap(Param& p, I v){
  double w=(v/55).h;
  if(p.e.l<.25||p.e.h>=.99999)return 1;
  double x=max(70.,(p.mu*sq(p.g)/(4*p.nu*p.eta)).l);
  double s=12.05+1.165*std::log(x/72)+3.2*w;
  if(!(s>=12&&s<17&&w<=.0189))return 1;
  Param y(I(s),I(.885),I(.01),I(w)*55);
  I e=1/rt(1+4*x*y.eta/sq(y.g));
  I M=y.G0*(1+e)+y.t/2*(1-e)-y.al*e;
  I val=sq(M)/(y.omega+e*(y.omega-y.eta)+sq(y.b)*e*(1-sq(e)));
  return min(1.,val.h);
}
#if LOW
double evaluate(Param& p,I v0){
    I step=I(10)/100/rt(p.V.h);
    I tx=I(p.t.l)*p.q.l;
    bool fixed=tx.l>0 && (p.t*p.q).h<tx.l*1.2;
    I st=step;
    if(fixed)step=tx*step/(p.t*p.q);
    int n=int(26.5/step.l)+1;
    if(((n+.5)*step*p.q).h>4.65){fixed=false;step=st;n=int(26.5/step.l)+1;}
    check(step.l>0&&(n*step).l>=26.5&&(step*1.21).l>=st.h&&((n+.5)*step*p.q).h<4.65);
    double target=cap(p,v0); if(target<.919)return .919-target;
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
        I s=b[2]/b[0];
        I k=m==0?I(1):1+p.x;
        I g=k*(2*c-p.x*sq(c)+sq(s));
        result=min(result,g.l-target);
    }
    return result;
}
#else
double verify(Param& p,I v0){
    I k0=p.k0;
    I step=I(11)/100/rt(p.V.h);
    I tx=I(p.t.l)*p.q.l;
    // Relative step uncertainty is costly in the small-q, lower-e region.
    bool fixed=(p.e.l>.8 || p.q.l>.06) && tx.l>0 && (p.t*p.q).h<tx.l*1.2;
    I st=step;
    if(fixed)step=tx*step/(p.t*p.q);
    int n;
    if constexpr(centered){
        n=int(29./step.l)+1;
        if(((n+.5)*step*p.q).h>2.68){fixed=false;step=st;n=int(29./step.l)+1;}
        check(step.l>0&&(n*step).l>=29&&(step*1.21).l>=st.h&&((n+.5)*step*p.q).h<2.68);
    }else{
        n=int(22./step.l)+1;
        check(step.l>0 && (n*step).l>=22 && (step*1.21).l>=st.h && ((n+.5)*step).h<27);
    }
    double target=cap(p,v0); if(target<.919)return .919-target;
    M3 a{},moments{};
    // At h=0 the second root contributes at most 1e-7 after the half weight.
    for(auto &m:a){for(auto &u:m)u=sym(1e-7);m[0]=m[0]+.5;}
    for(int j=1;j<=n;j++){
        // A block may be enclosed at once by a uniform real-axis majorant.
        if(j>=46 && j+5<=n){
            int len=min(j/6,n-j);
            I hx=I(j,j+len)*step,Y=hx*p.q,W=sq(Y);
            I x0=k0/(2+k0*W)+p.e*(k0-p.eta)/(2*(1+k0*W));
            I w0=p.b*(1-sq(p.b)*W/6)-Y/2;
            if((Y*p.t).h<=1&&w0.l>0)x0=x0+p.f*sq(w0)/2;
            I ex=x0*sq(hx)*(1-2/p.fr);
            if(ex.l>20){
                I u=1e4*sq(p.t)*sq(sq(1+hx))*aminus(ex);
                if(u.h<1e-5){
                    for(auto& row:moments)for(auto& v:row)v=v+sym(((len+1)*sq(1+hx)*u).h);
                    for(auto& row:a)for(auto& v: row)v=v+sym(((len+1)*u).h);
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
        I s=b[2]/b[0];
        I k=m==0?I(1):1+p.x;
        I g=k*(2*c-p.x*sq(c)+sq(s));
        result=min(result,g.l-target);
    }
    return result;
}
#endif
}
using continuous_test::operator<<;
constexpr int rmin=LOW?88:124;
long long attempts=0,leaves=0,discard=0;
double minscore=1;
void cover(I t,I e,I q,I v=I(0,1),int depth=0){
    // For q bounded away from zero retain only integral row indices.
    if(q.l>=.02){
        I range=1/sq(q); double r0=max(double(rmin),ceil(range.l)),r1=min(LOW?124.:3000.,floor(range.h));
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
    if((p.mu*sq(p.g)).l>(4*810*p.nu*p.eta).h||(p.mu*sq(p.g)).h<(4*70*p.nu*p.eta).l||!p.need||(e*p.b).h<1||
       (sq(p.x)*p.mu).l>p.lim.h||p.x.l>(I(1)/rmin).h){++discard;return;}
    double dt=(t.h-t.l)/(.04*t.h);
    double de=(e.h-e.l)/min(.045,(1.04-e.h)*.23);
    double dq=(q.h-q.l)/max(.006,.09*q.l);
    if(t.h<=9) {dt*=.65;de*=.7;dq*=.7;}
    if(e.h>.92 && e.l<.999 && q.h>.05){dq*=1.2;de*=1.8;dt*=.65;}
    if(e.l>.999) {dt*=.3;dq*=.55;}
    double dv=.052*t.h*(v.h-v.l);
    double score=-1;double scale=max(max(dt,de),dq);
    if(scale<=1.5 || (t.l>=30&&scale<=2.5)){
        ++attempts;
        try{
#if LOW
score=lattice_test::evaluate(p,v);
#else
score=lattice_test::verify(p,v);
#endif
}catch(Split&){}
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
 static_assert(std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits==53);
 if(std::fegetround()!=FE_TONEAREST||argc!=7)return 2;
 int l=std::atoi(argv[1]),u=std::atoi(argv[2]),el=std::atoi(argv[3]),eu=std::atoi(argv[4]),r=std::atoi(argv[5]),rr=std::atoi(argv[6]);
 if(l<8||u>20||l>=u||el<0||eu>1000||el>=eu||r!=rmin||rr!=(LOW?124:0))return 3;
 cover(I(l,u),I(el,eu)/1000,rr?1/rt(I(r,rr)):I(0,(1/rt(I(r))).h));
 std::cout<<std::setprecision(9)<<"PASS "<<l<<" "<<u<<" e "<<el<<" "<<eu<<" r "<<r<<" "<<rr<<" leaves "<<leaves<<" attempts "<<attempts<<" skip "<<discard<<" margin "<<minscore<<"\n";
}
