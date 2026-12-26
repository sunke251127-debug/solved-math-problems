// Finite lattice saddle chart for 384 <= k < infinity. The binary64 interval type
// and the exp(-t) enclosure are shared with the outer contour proof.
#define FRONTIER_EMBED
#include "envelope_high.cpp"
#undef FRONTIER_EMBED
#include <array>
#include <iomanip>
#include <string>
namespace saddle {
constexpr int N=22, M=2*N;
constexpr double base=384;
I pos(I x){check(x.l>0);return x;}
struct A{
    I f,d,dd,z,v;
    A(double a=0):f(a){}
    A(I a,I b=0,I c=0,I w=0,I q=0):f(a),d(b),dd(c),z(w),v(q){}
};
A operator+(A a,A b){return {a.f+b.f,a.d+b.d,a.dd+b.dd,a.z+b.z,a.v+b.v};}
A operator-(A a,A b){return {a.f-b.f,a.d-b.d,a.dd-b.dd,a.z-b.z,a.v-b.v};}
A operator-(A x){return {-x.f,-x.d,-x.dd,-x.z,-x.v};}
A operator*(A a,A b){
    return {a.f*b.f,a.d*b.f+a.f*b.d,a.dd*b.f+2*a.d*b.d+a.f*b.dd,a.z*b.f+a.f*b.z,a.v*b.f+a.f*b.v};
}
A mul(A a,I b){return {a.f*b,a.d*b,a.dd*b,a.z*b,a.v*b};}
A inv(A x){
    I c=1/x.f,b=-sq(c);
    return {c,b*x.d,b*(x.dd-2*c*sq(x.d)),b*x.z,b*x.v};
}
A operator/(A a,A b){return a*inv(b);}
A rootA(A a){
    I f=rt(a.f);I d=a.d/(2*f);
    return {f,d,(a.dd-2*sq(d))/(2*f),a.z/(2*f),a.v/(2*f)};
}
A E(A t){
    I h=hull(eminus(t.f.l),eminus(t.f.h));
    return {h,-h,h,0}; // only for t itself
}
using P=std::array<A,M+1>;
P operator+(const P& u,const P& v){
    P r;
    for(int i=0;i<=M;i++)r[i]=u[i]+v[i];return r;
}
P operator-(const P& u,const P& v){
    P r;
    for(int i=0;i<=M;i++)r[i]=u[i]-v[i];return r;
}
P operator*(const P& u,const P& v){
    P r;
    for(int i=0;i<=M;i++)for(int j=0;j<=M-i;j++)
        r[i+j]=r[i+j]+u[i]*v[j];
    return r;
}
P scale(const P& a,A t){
    P b;
    for(int i=0;i<=M;i++)b[i]=a[i]*t;
    return b;
}
P powR(const P& u,double c,A init,int d=M){
    P x;x[0]=init;A v=inv(u[0]);
    for(int i=1;i<=d;i++){
        A a;
        for(int j=1;j<=i;j++)a=a+mul(u[j]*x[i-j],(c+1)*j-i);
        x[i]=mul(v*a,1/I(i));
    }
    return x;
}
P logR(const P& u){
    P x;A v=inv(u[0]);
    for(int i=1;i<=M;i++){
        A a=mul(u[i],i);
        for(int j=1;j<i;j++)a=a-mul(u[i-j]*x[j],j);
        x[i]=mul(v*a,1/I(i));
    }
    return x;
}
struct Eval{A t;I d;};
using Series=std::array<A,N>;
Eval eval(const Series& s,int last,I h){
    A v;I d;
    for(int i=last;i>=0;i--){
        d=d*h+v.f;
        v=mul(v,h)+s[i];
    }
    return {v,d};
}
P sinc(A x){
    // F(xb)=sum (xb)^i/(i+1)!, b=1+w/8. Taylor remainder by Cauchy.
    P p;p[0]=1;A a(1);
    for(int i=1;i<=10;++i){
        a=mul(a*x,1/I(i+1));I f=1;
        for(int j=0;j<=i;++j){p[j]=p[j]+mul(a,f);f=f*(i-j)/(8*(j+1));}
    }
    I r(-1e-34,1e-34);
    for(auto& z:p)z=z+A(r,r,r,r,r);
    return p;
}
I vfull(0,hi(1./381288));
struct Basis{
    A H;
    Series D[4],L[4],S[4],Q[4];
    Basis(I x,I y,I d=vfull){
        // formal variable w, physical increment s=w/8
        A t(x,1),l(y,0,0,1),dv(d,0,0,0,1);
        P e;e[0]=E(t);
        for(int i=1;i<=M;i++)e[i]=mul(-e[i-1]*t,1/I(8*i));
        P one;one[0]=1;
        P b=one;b[1]=.125;
        P u=one-e;
        P fexp=sinc(t*dv),bb=b*fexp;
        P phi=u*u+scale((bb*bb)*e,4*l*t*t);
        A f=rootA(phi[0]);
        P v=powR(phi,.5,f);
        P num=u+v;
        P r=scale(num,inv(num[0]))*powR(bb,-2,1);
        r[0]=1;
        A slope=u[0]/f,alpha=t*e[0]/u[0];
        A g0=inv(bb[0]),g1=g0+t*dv,omega=g0*g1;
        A a=g1-alpha,p=t/2-a;
        A eta=alpha*(t+alpha);
        A mean=g1+slope*a+(1-slope)*t/2;
        A var=omega+slope*(omega-eta)+p*p*slope*(1-slope*slope);
        H=mean*mean/var;
        r[1]=mul(-mean,.125);
        P g=logR(num)-scale(logR(bb),2);
        P rate;rate[0]=var/2;
        for(int i=1;i<=M-2;i++)rate[i]=mul(g[i+2],64);
        // lower row amplitude, center amplitude, sum and half-difference
        P a0=powR(phi,-.5,1);
        P shift=one+scale(bb*powR(num,-1,inv(num[0])),2*dv*t);
        shift=scale(shift,inv(shift[0]));shift[0]=1;
        bb=scale(bb,inv(bb[0]));bb[0]=1;
        P left[4]={(bb*bb)*(a0*r)*shift,(bb*a0)*shift,bb*a0,a0};
        P mid[4],add[4],diff[4];
        P sb=(r-one)*(r-one),sd=scale((r-one)*(r+one),.5);
        for(int i=0;i<4;i++){
            mid[i]=left[i]*r;mid[i][0]=1;
            add[i]=left[i]*sb;add[i][0]=add[i][1]=A();
            diff[i]=left[i]*sd;diff[i][0]=A();
        }
        A c=inv(rootA(rate[0]));
        for(int j=0;j<N;j++){
            P h=powR(rate,-j-.5,c,2*j);
            for(int i=0;i<4;i++){
                auto dot=[&](const P& g,int start){
                    A t;
                    for(int k=start;k<=2*j;k++)t=t+g[k]*h[2*j-k];return t;
                };
                D[i][j]=dot(mid[i],0);
                if(j){
                    L[i][j-1]=mul(dot(add[i],2),base);
                    S[i][j-1]=mul(dot(diff[i],1),base);
                }
            }
            c=mul(c/rate[0],-I(2*j+1)/12);
        }
        for(int i=0;i<4;i++){
            L[i][0]=-H*D[i][0];
            // Q=(L+H D)/q, where q=1/k.
            for(int j=0;j<=N-2;j++)Q[i][j]=mul(L[i][j+1]+H*D[i][j+1],base);
        }
    }
};
A remainder(double r){  // errors before dividing by q or q^2
    I b=I(-1,1)*(I(3)/1e14)*r;
    return {b,b*2048,b*8388608,b*128,b*524288};
}
struct Result{
    A gap,C;
    I speed;
};
Result bounds(const Basis& b,int i,I h,bool dbg){
    // h=384/k. Use a polynomial model for comparison across different integers.
    auto d=eval(b.D[i],N-1,h),l=eval(b.L[i],N-2,h),s=eval(b.S[i],N-2,h),n=eval(b.Q[i],N-2,h);
    A D=d.t+remainder(1);
    A L=l.t+remainder(4*base);
    A S=s.t+remainder(base);
    A J=n.t+remainder(4*base*base)+mul(b.H*remainder(1),base);
    I q=h/base;
    if(dbg)std::cerr<<"D "<<D.f.l<<" "<<D.f.h<<" L "<<l.t.f.l<<" "<<l.t.f.h<<" S "<<s.t.f.l<<" "<<s.t.f.h<<" J "<<n.t.f.l<<" "<<n.t.f.h<<std::endl;
    check(D.f.l>.35&&mag(L.f)<8&&mag(S.f)<8&&mag(J.f)<8);
    A d1=inv(D);
    A w=J*d1+(L*L/4-S*S)*d1*d1;
    A C=b.H+A(1/(1+2*q))-mul(w,1+q);
    A gap=b.H-1+mul(C,q);
    I p=1/d.t.f;
    // analytic derivative in h of the polynomial-quotient comparison
    I v=sq(l.t.f)/4-sq(s.t.f);
    I r=n.t.f*p+v*sq(p);
    I dr=(n.d-p*d.d*n.t.f)*p+
         (l.t.f*l.d/2-2*s.t.f*s.d-2*p*d.d*v)*sq(p);
    I speed=b.H.f+1/sq(1+2*q)-(1+2*q)*r-(1+q)*h*dr;
    if(dbg)std::cerr<<"H "<<b.H.f.l<<" "<<b.H.f.h<<" Gt "<<gap.d.l<<" "<<gap.d.h<<" Gtt "<<gap.dd.l<<" "<<gap.dd.h<<" Gz "<<gap.z.l<<" "<<gap.z.h<<" C "<<C.f.l<<" "<<C.f.h<<" speed "<<speed.l<<" "<<speed.h<<" gap "<<gap.f.l<<" "<<gap.f.h<<std::endl;
    return {gap,C,speed};
}

void tighten(A& a,const A& c,I dx,I dz,I dv){
    a.f=meet(a.f,c.f+a.d*dx+a.z*dz+a.v*dv);
}
void center(Basis& r,I t,I z,I v=vfull){
    I x((t.l+t.h)/2),y((z.l+z.h)/2);
    I a((v.l+v.h)/2);
    Basis c(x,y,a);
    tighten(r.H,c.H,t-x,z-y,v-a);
    for(int i=0;i<4;i++)for(int j=0;j<N;j++){
        tighten(r.D[i][j],c.D[i][j],t-x,z-y,v-a);tighten(r.L[i][j],c.L[i][j],t-x,z-y,v-a);
        tighten(r.S[i][j],c.S[i][j],t-x,z-y,v-a);tighten(r.Q[i][j],c.Q[i][j],t-x,z-y,v-a);
    }
}
long long tests=0,leaves=0;
void chart(I t,I z,int mode,bool dbg){
    ++tests;
    Basis B(t,z);
    if(mode==1)center(B,t,z);
    check(B.H.f.l>.8&&B.H.f.h<1.3);
    for(int i=0;i<4;i++){
        auto r=bounds(B,i,I(0,1),dbg);
        if(mode<=1)check(r.gap.dd.l>.051&&r.gap.dd.h<.49);
        if(mode==1){
            check(r.gap.z.h<-.00071&&r.gap.z.l>-.00399&&mag(r.gap.v)<1000);
            if(!i){
                check(r.C.f.h<-.25&&r.C.f.l>-.95);
                check(r.speed.h<-.2&&r.speed.l>-1.01);
            }else check(r.C.f.l>.02&&r.C.f.h<.8);
        }
        if(mode==2)check(r.gap.d.h<-.0001);
        if(mode==3)check(r.gap.d.l>.0001);
    }
}
void prove(I t,I z,int mode,int depth=0){
    try{chart(t,z,mode,false);++leaves;return;}catch(Split&){}
    if(depth>27){
        std::cerr<<std::setprecision(14)<<"unresolved "<<mode<<" "<<t.l<<" "<<t.h<<" "<<z.l<<" "<<z.h<<std::endl;
        try{chart(t,z,mode,true);}catch(Split&){}
        exit(1);
    }
    if((t.h-t.l)*65>z.h-z.l){
        double v=(t.l+t.h)/2;
        prove({t.l,v},z,mode,depth+1);prove({v,t.h},z,mode,depth+1);
    }else{
        double v=(z.l+z.h)/2;
        prove(t,{z.l,v},mode,depth+1);prove(t,{v,z.h},mode,depth+1);
    }
}
void band(int g){
    check(g>=0&&g<24);
    I z(70.125,73);
    if(g<22){
        I a=I(229+g)/20,b=I(230+g)/20;
        prove({a.l,b.h},z,(g>=9&&g<=12)?1:0);
    }else prove(I(g==22?119:121)/10,z,g-20);
    std::cout<<"PASS band "<<g<<" calls "<<tests<<" leaves "<<leaves<<std::endl;
}
void end(){
    I t=I(9591)/800;
    auto eval=[](I t,I z,I d,I q){
        Basis b(t,z,d);center(b,t,z,d);
        return bounds(b,0,q,false).gap;
    };
    // k=384 on two affine boundaries and k=infinity at a single density.
    double margin=100,tgrad=0,upper=-100,limit=-100;
    int n=128;
    for(int j=0;j<n;++j){
        I d=I(j,j+1)/(381288*n);
        A u=eval(t,I(71992)/1000+5500*d,d,1),v=eval(t,I(71994)/1000+5700*d,d,1);
        A w=eval(I(12011)/1000,I(7295)/100,d,0);
        if(!(u.f.l>2e-6&&mag(u.d)<.0002&&v.f.h<-3e-7&&w.f.h<-1e-5)){
            std::cerr<<"probe "<<j<<" "<<u.f.l<<" "<<mag(u.d)<<" "<<v.f.h<<" "<<w.f.h<<std::endl;
            exit(1);
        }
        margin=min(margin,u.f.l);tgrad=max(tgrad,mag(u.d));
        upper=max(upper,v.f.h);limit=max(limit,w.f.h);
    }
    std::cout<<"PASS k=384 probes "<<margin<<" "<<tgrad<<" "<<upper<<" "<<limit<<std::endl;
}
}
#ifndef SINGLE_SADDLE
int main(int argc,char**argv){
    static_assert(std::numeric_limits<double>::is_iec559&&std::numeric_limits<double>::digits==53);
    if(std::fegetround()!=FE_TONEAREST||argc!=2)return 2;
    int g=std::atoi(argv[1]);
    if(g==24)saddle::end();
    else saddle::band(g);
}

#endif
