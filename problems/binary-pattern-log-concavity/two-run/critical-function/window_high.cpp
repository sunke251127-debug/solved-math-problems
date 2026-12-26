// Uniform high-column inequalities for the remaining finite parameter range.
// See 03-window-high.md for quadrature and error bounds.
#include <algorithm>
#include <array>
#include <cmath>
#include <limits>
#include <iostream>
#include <cassert>
#include <cfenv>
#include <stdexcept>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <string>
#include <vector>
using std::min; using std::max; using std::abs;
#ifdef __FAST_MATH__
#error This checker requires strict floating-point arithmetic.
#endif
#ifdef BRIDGE
constexpr bool bridge=true;
#else
constexpr bool bridge=false;
#endif
constexpr double eps=0x1p-49, tiny=0x1p-90;
inline double lo(double x){return x-(abs(x)*eps+tiny);}
inline double hi(double x){return x+(abs(x)*eps+tiny);}
struct Split {};
inline void check(bool x){if(!x) throw Split{};}
struct I{
    double l,h;
    I(double a=0):l(a),h(a){}
    I(double a,double b):l(a),h(b){}
};
inline I pad(double a,double b){return {lo(a),hi(b)};}
inline I operator+(I a,I b){return pad(a.l+b.l,a.h+b.h);}
inline I operator-(I a,I b){return pad(a.l-b.h,a.h-b.l);}
inline I operator-(I a){return {-a.h,-a.l};}
inline I operator*(I a,I b){
    double p=a.l*b.l,q=a.l*b.h,r=a.h*b.l,s=a.h*b.h;
    return pad(min(min(p,q),min(r,s)),max(max(p,q),max(r,s)));
}
inline I sq(I a){
    double p=a.l*a.l,q=a.h*a.h;
    return {a.l<=0&&a.h>=0?0:lo(min(p,q)),hi(max(p,q))};
}
inline I operator/(I a,I b){
    check(b.l>0);
    return a*pad(1/b.h,1/b.l);
}
inline I meet(I x,I y){
    I a(max(x.l,y.l),min(x.h,y.h));
    if(!(a.l<=a.h)) throw std::logic_error("inconsistent enclosures");
    return a;
}
inline I hull(I x,I y){return {min(x.l,y.l),max(x.h,y.h)};}
inline double mag(I x){return max(abs(x.l),abs(x.h));}
inline I rt(I a){
    check(a.l>0);
    I q=pad(std::sqrt(a.l),std::sqrt(a.h));
    check(q.l>0 && sq(I(q.l)).h<=a.l && sq(I(q.h)).l>=a.h);
    return q;
}
inline I eminus(I x){
    // exp(-x), -0.01 <= x <= 256. Taylor on [-1,1], then 8 squares.
    check(x.l>=-0.01 && x.h<=256);
    I t=x/256;
    I f=1;
    for(int j=17;j>=1;--j)f=1+t*f/j;
    f=f+I(-1e-15,1e-15);
    f=1/f;
    for(int j=0;j<8;++j)f=sq(f);
    return f;
}
// sinc, (1-cos x)/x^2, (sinc x-1)/x^2, cos x
struct Trig{I s,c,d,e;};
inline Trig trig(I x){
    double m=(x.l+x.h)*0.5;
    I w=sq(I(m));
    int a=0;
    while(w.h>1 && a<9){w=w/4;++a;}
    check(w.h<=1);
    I c=1,d=1;
    for(int j=9;j>0;--j){
        c=1-w*c/((2*j+1)*(2*j+2));
        d=1-w*d/((2*j+2)*(2*j+3));
    }
    c=c/2+I(-1e-18,1e-18);
    d=-d/6+I(-1e-18,1e-18);
    I s=1+w*d,e=1-w*c;
    while(a--){
        d=(d*e-c)/4; c=sq(s)/2; s=s*e; e=2*sq(e)-1;
    }
    double r=mag(x-m);
    I h(-r,r);
    return {meet(s+h/2,I(-1,1)), meet(c+h/6,I(0,.5)),
            meet(d+h/24,I(-.167,.167)),meet(e+h,I(-1,1))};
}
// atan(x)/x on |x|<=1.2. The crude bound already suffices here.
inline I aratio(I x){return meet(1-sq(x)*I(0,1)/3,I(0,1));}
inline I lograte(I m,I p){
    // m=|R|^2, p=(m-1)/y^2. -log(m)/(2y^2).
    check(m.l>.04 && m.h<1.5);
    I q=sq((1-m)/(1+m));
    check(q.h<1);
    I h=I(1)/25+q/(27*(1-q))*I(0,1);
    for(int i=11;i>=0;--i)h=I(1)/(2*i+1)+q*h;
    return -p*h/(1+m);
}
static I y,w;
struct J{
    // z=a+i y b+y^2 c+i y^3 d = X+i y H. c=c0+y^2 g.
    I a,b,c,d,c0,g,X,H;
    J(I A,I B,I C,I D,I C0,I G):a(A),b(B),c(C),d(D),c0(C0),g(G){
        c=meet(c,c0+w*g);
        if(w.l>0)g=meet(g,(c-c0)/w);
        X=a+w*c;H=b+w*d;
    }
    J(I A,I B,I C,I D,I C0,I G,I x,I h):J(A,B,C,D,C0,G){
        X=meet(X,x);H=meet(H,h);
        if(w.l>0){c=meet(c,(X-a)/w);d=meet(d,(H-b)/w);g=meet(g,(c-c0)/w);}
    }
    I n0()const{return 2*a*c0+sq(b);}
    I n4()const{return 2*a*g+sq(c)+(H+b)*d;}
    I n2()const{return meet((a+X)*c+sq(H),n0()+w*n4());}
    I norm()const{return meet(sq(a)+w*n2(),sq(X)+w*sq(H));}
};
inline J operator+(J f,J g){return {f.a+g.a,f.b+g.b,f.c+g.c,f.d+g.d,
    f.c0+g.c0,f.g+g.g,f.X+g.X,f.H+g.H};}
inline J operator*(I t,J g){return {t*g.a,t*g.b,t*g.c,t*g.d,t*g.c0,t*g.g,t*g.X,t*g.H};}
inline J operator*(J f,J g){
    return {f.a*g.a,f.a*g.b+f.b*g.a,
        f.c*g.X+f.a*g.c-f.H*g.H, f.d*g.X+f.b*g.c+f.c*g.H+f.a*g.d,
        f.a*g.c0+f.c0*g.a-f.b*g.b,
        f.a*g.g+f.g*g.a+f.c*g.c-f.d*g.H-f.b*g.d,
        f.X*g.X-w*f.H*g.H,f.X*g.H+f.H*g.X};
}
inline J inverse(J z){
    I n=z.norm(),a=1/z.a,b=-z.b/sq(z.a);
    I c=(z.c-a*z.n2())/n,d=(-z.d-b*z.n2())/n;
    I c0=(z.c0-a*z.n0())/sq(z.a);
    I g;
    // n(z) = n(0) + y^2 n2(0) + y^4 n4(y)
    // Use the full inverse in front of n4(y).
    g=(z.g-z.X*z.n4()/n-c*z.n0())/sq(z.a);
    return {a,b,c,d,c0,g,z.X/n,-z.H/n};
}
inline J root(J z){
    I n=rt(z.norm()),x;
    if(z.X.h<0){
        check(z.H.l>0||z.H.h<0);
        x=y*(z.H.l>0?z.H:-z.H)/rt(2*(n-z.X));
    }else x=rt((n+z.X)/2);
    I a=rt(z.a),b=z.b/(2*a),c=(z.n2()/(n+z.a)+z.c)/(2*(x+a));
    I d=(z.d-2*b*c)/(2*x),h=z.H/(2*x);
    if(z.X.h<0)h=meet(h,(z.H.l>0?I(1):I(-1))*rt((n-z.X)/2)/y);
    return {a,b,c,d,(z.c0+sq(b))/(2*a),(z.g-sq(c)+(h+b)*d)/(2*a),x,h};
}
inline I cos4(I x){return meet(I(1)/24-sq(x)*I(0,1)/720,I(0,hi(1./24)));}
inline J wave(I t){
    Trig m=trig(t*y);
    return {1,t,-sq(t)*m.c,t*sq(t)*m.d,-sq(t)/2,sq(sq(t))*cos4(t*y),m.e,t*m.s};
}

struct Node{I x,w;};
#include "window_gauss.hpp"
static bool largeH=false;
static bool freeVar=false;
static double uH=2;
static int lowr=160;
static I cap[2800],slope[2800]; // normalized activity cap, and slope in 1/p
static I extend_lo(I t,double x){return {max(t.l,x),max(t.h,x)};}
static I extend_hi(I t,double x){return {min(t.l,x),min(t.h,x)};}
static I expneg(I x){
    if(x.l>120)return {0,1e-48};
    if(x.h>=180)return {0,eminus(x.l).h};
    return eminus(x);
}
struct Param{
    I t,z;
    bool far;
    I step,H,alpha,eta,G,g,omega,e,a,b,f,W,M,V,drift;
    I driftmax,slope,lambda;
    Param(I t,I z,I v,I cap,I slope,bool far=false):t(t),z(z),far(far),step(v),slope(slope){
        H=meet(t*v,I(0,4.001));
        auto vals=[](double b){
            I x=b,q=eminus(x);
            I A= x/(1-q),B=x*q/(1-q);
            return std::array<I,3>{A,B,A*B};
        };
        auto point=[&](double b){
            if(b<.05){
                I x=b,u=sq(x)*I(0,hi(1./12));
                return std::array<I,3>{1+x/2+u,1-x/2+u,1-u};
            }
            return vals(b);
        };
        auto x=point(H.l),y=point(H.h);
        G=hull(x[0],y[0]);g=hull(x[1],y[1]);omega=hull(x[2],y[2]);
        auto l=vals(t.l),r=vals(t.h);
        alpha=hull(l[1],r[1]);eta=hull(l[2],r[2]);

        lambda=z*cap;
        if(far){
            alpha=eta=I(0,1e-19);
            e=I(1-1e-13,1);
        }else if(freeVar)e=z;
        else e=meet(1/rt(1+4*lambda*eta/sq(g)),I(0,1));
        a=G-alpha;b=t/2-a;W=omega-eta;f=e*(1-sq(e));
        M=meet(G+e*a+(1-e)*t/2,G+t/2-e*b);
        V=omega+e*W+sq(b)*f;
        if(far){
            M=2*G+I(-1e-12,1e-12);
            V=2*omega+I(-1e-10,1e-10);
        }
        I z0=H/g/(far?I(1-1e-14,1):1-eminus(t))*2*e/(1+e);
        driftmax=z0/(1+z0);drift=hull(0,driftmax);
    }
    I Fe(){return -2*M*b-W-sq(b)*(1-3*sq(e));}
    I F(){return sq(M)-V;}
    I Ft(){
        I od=omega*(2+H-2*G)/t;
        I wd=od+2*(t/2-1+alpha)*eta/t;
        return 2*M*(M-V)/t-od-f*b/t*W-e*wd-2*b*(.5-(a-W)/t)*f-sq(b)*f*b/t*(1-3*sq(e));
    }
    I Fv(){
        I gd=.5+H*I(0,hi(1./6));
        I om=-H*I(0,hi(1./6));
        I ed=-f*(z*slope/lambda-2*t*(gd-1)/g)/2;
        return (2*M*(1+e)+2*b*f)*t*gd-(1+e)*t*om+Fe()*ed;
    }
};
static int pmn=8,pmx=2624;
struct Box{
    int a,b;I t,z;bool far;
    I v,c,sl;
    Box(int a,int b,I t,I z,bool far=false):a(a),b(b),t(t),z(z),far(far){
        v=1/I(a,b);c=cap[a];sl=a<b?slope[a]:I(0);
        for(int i=a+1;i<=b;++i){
            c=hull(c,cap[i]);
            if(i<b)sl=hull(sl,slope[i]);
        }
    }
    I bound(Param& p)const{
        if(freeVar||far||p.F().l>.6)return p.F();
        double mid=(t.l+t.h)*.5;
        I s=p.Fe();
        I zz=s.l>=0?I(z.h):s.h<=0?I(z.l):z;
        Param h(t,zz,v,c,sl),k(mid,zz,v,c,sl);
        I f=k.F();
        if(zz.l==zz.h && zz.l>0 && a<b && (t*v).h<4){
            I g=k.Fv();
            int index=g.l>=0?b:g.h<=0?a:(a+b)/2;
            Param d(mid,zz,1/I(index),cap[index],0);
            f=meet(f,d.F()+(k.step-d.step)*g);
        }
        // Lower bound over z; reevaluate at a favorable endpoint when monotone.
        I u=f+(t-mid)*h.Ft();
        check(u.l<=p.F().h);
        return {max(u.l,p.F().l),p.F().h};
    }
};
// A=T^m exp(-i m y)*amplitude, Q=(1-(R+1/R)/2)/y^2
struct Amp{I c,h,bx,bh,bc;};
struct Data{I P,F,L; Amp a[3];};
inline I logquot(I n){
    // 2(-log n + n-1)/(1-n)^2 = sum_{j>=0} 2(1-n)^j/(j+2)
    I t=meet(1-n,I(0,.92));
    I s=I(2)/16+I(0,2)*t/(17*(1-t));
    for(int j=13;j>=0;--j)s=I(2)/(j+2)+t*s;
    return s;
}
Data data(Param& p,I& factor,I& sn){
    I t=p.t;
    Trig h=trig(t*y); I a=p.alpha;
    J U(1,-a,a*t*h.c,-a*sq(t)*h.d,a*t/2,-a*t*sq(t)*cos4(t*y),1+w*a*t*h.c,-a*h.s);
    J E=(1-sq(p.e))*wave(t);
    if(p.far){
        I u(-1e-6,1e-6);
        U=J(1,-a,u,u,u,u);
        E=J(1-sq(p.e),u,u,u,u,u);
    }
    // (e^(H(1-iy))-1)/(e^H-1)
    I G=p.G, H=p.H; Trig d=trig(H*y);
    J T=inverse(J(1,-G,-G*H*d.c,-G*sq(H)*d.d,-G*H/2,G*sq(H)*H*cos4(H*y),
                  1-w*G*H*d.c,-G*d.s));
    T.a=1;T.b=G;
    J Q=U*T;
    Q.a=1;Q.b=p.a;
    // Characteristic function of a variable on [0,t].
    if(!p.far){Q.c=meet(Q.c,{-hi(sq(t).h/2),0});
    Q.d=meet(Q.d,{-hi((sq(t)*t).h/6),0});
    Q.g=meet(Q.g,{0,hi(sq(sq(t)).h/24)});}
    J D=sq(p.e)*(Q*Q)+E;
    D.a=1;
    auto rootD=[&](){
        if(!p.far&&p.e.h<.65){
            J Z=Q*wave(-t/2);
            J d=sq(p.e)*(Z*Z)+J(1-sq(p.e),0,0,0,0,0);
            d.X=meet(d.X,I((1-2*sq(p.e)).l,1));
            J h=root(d);
            return h*wave(t/2);
        }
        return root(D);
    };
    J B=rootD();
    B.a=1;
    I aa=p.e/(1+p.e);
    J S=aa*Q+(1-aa)*B;
    S.a=1;
    // (1-e^2)*exp(i t y)/(1+e)^2 gives minus the product of the two normalized roots.
    sn=(1-p.e)/(1+p.e)/rt(S.norm()); // |S_-|
    factor=1/rt(B.norm());
    if(p.e.h<.65){
        factor.h=min(factor.h,(1/rt(1-2*sq(p.e))).h);
        I re=1-w*(sq(p.b)+p.W)/2;
        if(re.l>=0){
            I g=p.e*re;
            I rho=(1-p.e)/(1+p.e);
            sn.h=min(sn.h,((1-p.e)/(rt(1-sq(p.e)+sq(g))+g)).h);
        }
    }
    J A=(S+p.drift*(J(1,0,0,0,0,0)+I(-1)*S))*inverse(B);
    A.a=1;
    J R=S*T;
    R.a=1;R.b=p.M;
    R.c0=meet(R.c0,-(sq(p.M)+p.V)/2);
    R.c=meet(R.c,R.c0+w*R.g);
    R.X=meet(R.X,1+w*R.c); R.H=meet(R.H,p.M+w*R.d);
    I n=meet(R.norm(),I(0,min((1/(1+I(.12,.13)*w)).h,1.)));
    check(n.l>.08);
    I n2=meet(R.n2(),-p.V+w*R.n4());
    if(w.l>0)n2=meet(n2,(n-1)/w);
    I P=lograte(n,n2);
    P.l=max(P.l,lo(largeH?.056:.198));check(P.l<=P.h);
    I n4=R.n4();
    if(w.l>0)n4=meet(n4,(n2+p.V)/w);
    I L=n4/2-sq(n2)*logquot(n)/4;
    if(w.l>0)L=meet(L,(p.V/2-P)/w);
    P=meet(P,p.V/2-w*L);
    J O=R*wave(-p.M);
    check(O.X.l>.01);
    I v=O.d/O.X;
    I F=v*aratio(v*w*y);
    // First divided difference, used only up to order two.
    I cD=R.d,hD=-R.c,xD=R.H;
    I X=((sq(R.H)-w*sq(R.c))*R.X-2*w*R.c*sq(R.H))/(2*n);
    X=meet(X,(-R.c*(n+1)+n2)/(2*n));
    I Y=-R.H*n2/(2*n);
    I s0=sq(R.b)/2;
    I X2=(cD*(R.b+xD)-sq(hD))/2;
    // R*(X+i y Y)=(R.H-i y R.c)^2/2
    X2=X2-R.c*s0+R.H*Y;
    if(R.X.l>0)X2=X2/R.X;
    else X2=(-R.g*(n+1)+n4-(R.c0+sq(p.M))*n2)/(2*n);
    if(w.l>0)X2=meet(X2,(X-s0)/w);

    if(w.l>0)X=meet(X,(1-R.X*(1+1/n)/2)/w);
    Data answer={P,F,L,{}};
    J T0=T*wave(-1);
    for(int l=0;l<3;++l){
        if(l){A=A*T0;A.a=1;}
        answer.a[l]={A.c,A.H,A.X*X-w*A.H*Y,A.H*X+A.X*Y,A.c*X+X2-A.H*Y};
    }
    return answer;
}

#include "window_series.hpp"
static long long calls=0,pass=0,nodes=0,whole=0;
static double debugY=0;
static bool dbg=false;
static I pow_n(I x,int n){
    if(n==0)return 1;
    if(x.h<.1 &&n>65)return {0,1e-64};
    I q=1;
    while(n){
        if(n&1)q=q*x;
        n>>=1;
        if(n)x=sq(x);
    }
    return q;
}
static I penalty(I upper,I rate,int r){
    double a=upper.h;
    check(a>=0&&a<1&&a<1-2./r);
    // r * a^(r-1) decreasing
    return I(2.01)*r*pow_n(I(a),r-1)*rate;
}
static I basic(I x,I q,Param& p,I& u,I& damp){
    // (|T| Phi)^(r-1)
    I c=p.omega*sq(extend_lo(1-sq(p.H*y)/24,0));
    c.l=max(c.l,largeH?.12:.5);
    c.h=max(c.h,c.l);
    I a=sq(y);
    I one=1+c*a;
    I g=extend_lo(c-p.eta,0);
    u=c/(2+c*a);
    I p0=u+p.e*g/(2*one);
    I h=extend_lo(1-sq(p.b)*a/6,0);
#ifdef SMALL_MODES
    if((p.b*y).h<3.14&&p.b.l>0)h=extend_lo(h,trig((p.b*y).h).s.l);
#endif
    I b=extend_lo(h*h*sq(p.b),0);
    double t=b.l>0?rt(b).l:0;
    damp=p0+p.f*sq(extend_lo(t-p.W*y/2,0))/2;
    return expneg(x*(1-q)*p0);
}
static int mfirst=0,mlast=3;
#ifdef SINGLE_WEIGHT
static I single_target(I);
static I single_bound(Param&);
#endif
static double level(Param& p,SmallArc& arc,I lead,I s,I& detail){
#ifdef SINGLE_WEIGHT
    I half=single_target(p.lambda)/2;
#else
    const I half=.5;
#endif
    const I q=sq(s)/lowr,scale=s/rt(lowr);
    int rmin=max(lowr,int(min(1e9,(1/I(q.h)).l)));
#ifdef OUTER_BAND
    const Node* rule=Q512;
    const int parts=largeH?8:(p.t.h<=22?0:(p.t.h<=40?1:2));
    const int N=parts?512*parts:256;
#ifdef SMALL_MODES
    const bool smallE=p.e.h<=.004;
#else
    const bool smallE=false;
#endif
    const double end=largeH?24:12;
    I loss=.000008;
#else
    const Node* rule=largeH?Q848:Q512;
#ifdef RECOVERY_HIGH
    const int parts=p.t.h<=22?0:(p.t.h<=40?1:(p.t.h<=80?2:4));
    const int N=parts?512*parts:256;
    const bool smallE=p.e.h<=.001001;
#else
    const int N=largeH?424:256;
#endif
    const double end=largeH?20:12;
    I loss=largeH?I(.10):I(bridge?.00004:.000008);
#endif
    I tot[3]={};
    I shift=1.75+extend_hi(3*p.H,1.25);
    I info=0;
    for(int idx=0;idx<N;++idx){
        ++nodes;
#ifdef RECOVERY_HIGH
        const Node &u1=rule[idx%256];
        const int j1=idx/512;
        const double halfstep=parts?(end/2)/parts:end;
        I v=parts?halfstep*(I(2*j1+1)+(idx%512<256?-u1.x:u1.x)):12*u1.x;
        I step=halfstep*u1.w;
#else
        I v=end*rule[idx].x,step=end*rule[idx].w;
#endif
        y=v*scale;y.l=max(0.,y.l);w=sq(y);
        I x=sq(v);
        I g=expneg(p.V*x/2);
        I P0=x*sq(p.M)/2-half;
        I baseline=g*P0;
        I u0,damp;
        I decay=basic(x,q,p,u0,damp);
#ifdef RECOVERY_HIGH
        I fail=I(5000000)*(1+x)*decay;
#else
        I fail=I(250000)*(1+x)*decay;
#endif
        if(q.l>0)fail=meet(I(0,fail.h),I(0,(I(4.1)*decay/q).h));
#ifdef SMALL_MODES
        if(q.l>1e-12&&p.e.h>.3&&fail.h>1e-13){
            I adj=expneg(x*(1-2*q)*damp);
            fail=meet(I(0,fail.h),I(0,(I(4.1)*adj/sq(q)).h));
        }
#endif
        I g0=1-sq(p.t*y)/8;
        if(!p.far&&g0.l>.04){
            I adj=expneg(x*(1-q)*damp)/(g0*rt(g0));
            if(q.l>0)fail=meet(I(0,fail.h),I(0,(I(4.1)*adj/q).h));
        }
        fail=fail+baseline;
        double raw=-fail.h;
        auto crude=[&](){
            ++whole;
            for(auto &e:tot)e=e+step*raw;
        };
        if(raw> -1e-10){crude();continue;}
        try{
            I sn,factor;
            I sec;
            Data d;
            bool done=false;
            if(arc.ready()&&(disc*y).h<(arc.near?(bridge?.68:.6):.64)){
                try{
                    d=arc.bound(p,damp);
                    d.P=meet(d.P,p.V/2-w*d.L);
                    I c=p.omega*sq(1-sq(p.H*y)/24);
                    I u=c/(2+c*w);
                    d.P.l=max(d.P.l,u.l);
                    check(d.P.l<=d.P.h);
                    // |S_-| = rho |T| / |R|
                    I rate=(1-p.e)/(1+p.e)*(1/expneg(w*extend_lo(d.P-u,0)));
                    I lower;
                    if(arc.extended)lower=rt(I(3)/5/(1+w))*p.e;
                    else {
                        check(g0.l>0);
                        lower=g0*rt(g0);
                    }
                    sec=penalty(rate,expneg(x*(1-q)*u)/lower,rmin);
                    done=true;
                }catch(Split&){}
            }
            if(!done){
                d=arc.refine(data(p,factor,sn));
                d.P.l=max(d.P.l,damp.l);check(d.P.h>=d.P.l);
                I p0=u0;
#ifdef RECOVERY_HIGH
#ifdef SMALL_MODES
                if(smallE)sec=I(0,1e-8);
#else
                if(smallE)sec=I(0,1e-17);
#endif
                else
#endif
                sec=penalty(sn,factor*expneg((1-q)*x*p0),rmin);
            }
            I u=expneg(x*d.P);
#ifndef UNSHIFTED
            I psi=shift+x*d.F,ang=y*psi;
            Trig t=trig(ang);
            I co=meet(t.e,1-sq(ang)*t.c);
#endif
            I Lpart=hull(u,g)*sq(x)*d.L*P0;
            for(int m=0;m<3;++m){
#ifdef UNSHIFTED
                I psi=I(m)+x*d.F,ang=y*psi;
                Trig t=trig(ang);
                I co=meet(t.e,1-sq(ang)*t.c);
#endif
                auto A=d.a[m];
#ifdef SINGLE_WEIGHT
#if defined(RECOVERY_HIGH) && !defined(OUTER_BAND)
                I e=0;
#else
                I e=m==0?I(-38)/100:I(0);
#endif
#else
                I e=m==0?I(119)/1000:I(609)/1000;
#endif
                I h=half-q*e;
                I D=x*(-half*A.c+x*A.bc+h*A.bx)+e*(1+w*A.c);
                I P1=-h*A.h+(1+q*h)*x*A.bh;
                I corr=q*(u*(co*D-x*(sq(psi)*t.c*P0+psi*t.s*P1))+Lpart);
                I direct=u*(co*(-h*(1+w*A.c)+(1+h*q)*x*A.bx)-w*psi*t.s*P1)-baseline;
                corr=meet(corr,direct);
                double val=max(raw,(corr-sec).l);
                tot[m]=tot[m]+val*step;
                if(!m)info=info+sec*step;
            }
        }catch(Split&){crude();if(dbg && raw<-.0001 && v.l>debugY){debugY=v.l;}}
    }
    double a=lead.l;
    for(int i=mfirst;i<mlast;++i)a=min(a,(lead-loss+tot[i]).l);
    detail=info;
    return a;
}
static double test(Box& box,int div){
    ++calls;
    Param p(box.t,box.z,box.v,box.c,box.sl,box.far);
#ifdef SINGLE_WEIGHT
    I a=single_bound(p);
#else
    I a=box.bound(p);
#endif
    if(a.l<=0)return -1;
    I lead=I(1.25331413,1.25331415)*a/(2*p.V*rt(p.V));
#ifdef OUTER_BAND
    if(lead.l<.000008)return -1;
#else
    if(lead.l<(largeH?.10:bridge?.00004:.000008))return -1;
#endif
    auto group=[&](int mode,int split){
    div=split;
    if(mode==1)p.drift=p.driftmax;
    else if(mode==2)p.drift=0;
    mfirst=mode==2;
    SmallArc arc(p);
    auto compute=[&](int i,int j){
        I sec;
        double r=level(p,arc,lead,I(i,j)/div,sec);
        if(dbg&&j==div)std::cout<<" lead="<<lead.l<<" second="<<sec.h;
        return r;
    };
    auto go=[&](auto&& self,int i,int j)->double{
        double w=compute(i,j);
        if(w>0||i+1>=j)return w;
        int m=(i+j)/2;
        double b=self(self,m,j);
        if(b<=0)return b;
        return min(b,self(self,i,m));
    };
    double b=compute(div-1,div);
    if(b<=0 || div==1)return b;
    int right=div-1;
    for(int d=2;right>0;d*=2){
        int left=max(0,right-d);
        double r=go(go,left,right);
        if(r<=0)return r;
        b=min(b,r);right=left;
    }
    return b;
    };
    if(div<0)div=lead.l>.12?2:lead.l>.022?2:lead.l>.005?4:lead.l>.002?8:lead.l>.0007?16:32;
    if(!freeVar && (p.t.h>16||p.H.h>.65||p.far))div=max(div,largeH?16:(p.far?32:(p.H.h>1?16:8)));
    if(bridge&&lead.l<.05&&p.t.l>10)div=max(div,16);
    if(freeVar && p.t.h>5.5 && p.e.l<.32)div=max(div,p.t.h>7?8:4);
    if(lead.l>.003||box.a>=350||p.e.h<.5||box.far)return group(0,div);
    double x=group(1,div);
    if(x<=0)return x;
    return min(x,group(2,div));
}
static double value(int a,int b,I t,I z,int div){
    try{
        Box box(a,b,t,z);
        return test(box,div);
    }catch(Split&){return -5;}
}

static int action=0,ncap=0;
static int rtop=0;
static double worst=100;
static bool far=false;
static long long skip=0;
static int exactInfo=0;
void cover(int a,int b,I t,I z,int depth=0){
    if(!far){
        while(a<=b&&t.l>uH*a)++a;
        if(a>b){++skip;return;}
        t.h=min(t.h,uH*b);
    }
    int base=lowr;
    double dt=0,dz=0,dp=0;
    double best=-10.;
    int div=-1;
    try{
        Box box(a,b,t,z,far);
        if(far)box.v=z/64;
        if((t*box.v).h>4.00001)throw Split{};
        Param p(t,z,box.v,box.c,box.sl,far);
        if(action==2){
            // A narrow interval of N/(p r) for row indices below rtop.
            I s=(p.M+I(-3,2)/I(lowr,rtop))/t-box.v/I(lowr,rtop);
            if(s.l>=hi(.16) && s.h<=lo(.27)){
                if(bridge){++skip;return;}
                lowr=rtop;
            }
        }
        // Directions near fixed z=0 are parameterized by t; else vary in log-relative z.
        dt=(t.h-t.l)*max(.15,mag(p.b*2/t));
        dz=(z.h-z.l)/max(z.h,0.0001);
        dp=mag(box.v*0)+(box.v.h-box.v.l)*t.h*2+(box.c.h-box.c.l)/max(1.,box.c.h);
        if(far){dt=dp=0;dz=z.h-z.l;}
        if(t.l>9 && !far){
            // For large t the e interval can be tiny even when the whole activity varies.
            double ef=max(.00001,(1.-p.e.l)*min(1.,p.e.h*4.0));
            dt=(t.h-t.l)*(max(.03,ef)+1./a);
            dz=(z.h-z.l)/max(z.h,.00001)*min(1.,2.5*(1.-p.e.l));
            dp=(box.v.h-box.v.l)*t.h*1.25+(box.c.h-box.c.l)/max(1.,box.c.h)*min(1.,2.5*(1.-p.e.l));
        }
        if(t.l<5)dt=max(dt,(t.h-t.l)/max(.3,t.h));
        I f=box.bound(p);
        if(f.l>0 && max(dt,max(dz,dp))<3.0){
            double lead=(I(1.25331413)*f/(2*p.V*rt(p.V))).l;
            double span=max(dt,max(.75*dz,dp));
            if(span<max(.002,lead*62)||lead>.009){
                if(lead<.005 && span<.0001)div=128;
                best=test(box,div);
                if(best<=0 && span<(bridge?.12:.015) && div!=128)best=test(box,bridge?128:64);
                if(best<=0 && div==128&&span<1.e-6)best=test(box,1024);
            }
        }
    }catch(Split&){}
    if(best>0){++pass;worst=min(worst,best);lowr=base;return;}
    if(depth>=63){
        std::cerr<<std::setprecision(15)<<"FAIL p "<<a<<" "<<b<<" r "<<lowr<<" t "<<t.l<<" "<<t.h<<" z "<<z.l<<" "<<z.h
          <<" score "<<best<<" calls "<<calls<<" pass "<<pass<<" nodes "<<nodes<<std::endl;
        std::exit(1);
    }
    lowr=base;
    if(a<b&&(dp>=max(dt,dz)||!(dt>0||dz>0))){
        int mid=(a+b)/2;
        cover(a,mid,t,z,depth+1);
        cover(mid+1,b,t,z,depth+1);
    }else if(dt>=dz){
        double mid=(t.l+t.h)/2;
        cover(a,b,{t.l,mid},z,depth+1);
        cover(a,b,{mid,t.h},z,depth+1);
    }else{
        double mid=(z.l+z.h)/2;
        cover(a,b,t,{mid,z.h},depth+1);
        cover(a,b,t,{z.l,mid},depth+1);
    }
}

static void direct(I t,I v,I e,int dep=0){
    lowr=max(bridge?96:160,int((I(bridge?4.7:5)/e.h).l));
    Box box(8,8,t,e);box.v=v;
    Param p(t,e,v,box.c,0);
    if(e.h<(1/rt(1+4*I(bridge?97:1006)*p.eta/sq(p.g))).l){++skip;return;}
    double a=-1;
    try{
        a=test(box,dbg?exactInfo:-1);
        if(bridge&&!dbg && a<=0 && e.h-e.l<.08 && t.h-t.l<.3)a=test(box,16);
        if(bridge&&!dbg && a<=0 && e.h-e.l<.01 && t.h-t.l<.05)a=test(box,64);
    }catch(Split&){a=-2;}
    if(dbg){
        std::cout<<"test "<<a<<" "<<lowr<<" y "<<debugY<<std::endl;
        return;
    }
    if(a>0){++pass;worst=min(worst,a);return;}
    if(dep>=50){
        std::cerr<<std::setprecision(12)<<"FAIL direct t="<<t.l<<".."<<t.h<<" v="<<v.l<<".."<<v.h<<" e="<<e.l<<".."<<e.h<<" r="<<lowr<<" val "<<a<<" calls "<<calls<<std::endl;
        std::exit(1);
    }
    double tv=(t.h-t.l)*max(.1,1/(t.h+.1));
    double vv=(v.h-v.l)*t.h;
    double ev=(e.h-e.l)/max(.22,e.h);
    if(vv>max(tv,ev)){
        double c=(v.l+v.h)/2;
        direct(t,{v.l,c},e,dep+1);
        direct(t,{c,v.h},e,dep+1);
    }else if(tv>ev){
        double c=(t.l+t.h)/2;
        direct({t.l,c},v,e,dep+1);
        direct({c,t.h},v,e,dep+1);
    }else{
        double c=(e.l+e.h)/2;
        direct(t,v,{e.l,c},dep+1);
        direct(t,v,{c,e.h},dep+1);
    }
}
#if !defined(SINGLE_WEIGHT) && !defined(TIP_BODY)
int main(int argc,char**argv){
    static_assert(std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits==53);
    if(std::fegetround()!=FE_TONEAREST)return 2;
    int nc;
    std::cin>>nc;
    if(nc!=2624)return 3;
    static I inputs[2700];
    for(int i=8;i<=nc;++i){
        long long n;std::cin>>n;
        assert(n>0&&n<9000000000000000LL);
        inputs[i]=I(double(n))/(I(100000)*i*i);
        assert(inputs[i].h<1006);
    }
    int a,b,d;
    double tl,th,zl,zh;
    std::cout<<std::setprecision(9);
    while(std::cin>>a>>b>>lowr>>tl>>th>>zl>>zh>>d>>action>>rtop){
        if(a<8||a>b||b>nc||lowr<(bridge?96:160)||zh<zl)return 2;
        dbg=d>0;
        debugY=0;whole=nodes=calls=pass=skip=0;
        worst=100;
        largeH=action==3;uH=largeH?4:2;
        far=action==4;
        if(largeH&&lowr<800)return 2;
        if(action==2&&rtop<lowr)return 2;
        for(int i=a;i<=b;++i){
            cap[i]=action==1?extend_hi(inputs[i],165):inputs[i];
            if(i>a)slope[i-1]=(cap[i-1]-cap[i])*(i*(i-1));
        }
        freeVar=action==5;
        if(freeVar){
            exactInfo=d;direct(I(lo(tl),hi(th)),bridge?I(0,.004):I((double)rtop/8192,(double)lowr/8192),I(lo(zl),min(1.,hi(zh))));
            std::cout<<"PASS independent "<<tl<<" "<<th<<" "<<zl<<" "<<zh<<" calls "<<calls<<" leaves "<<pass<<" nodes "<<nodes<<" skip "<<skip<<" worst "<<worst<<std::endl;
            continue;
        }
        if(d>0){
            auto val=value(a,b,I(tl,th),I(zl,zh),d);
            std::cout<<" val="<<val<<" p="<<a<<".."<<b<<" r="<<lowr<<" t="<<tl<<".."<<th
            <<" z="<<zl<<".."<<zh<<" crude="<<whole<<"/"<<nodes<<" y="<<debugY<<std::endl;
            continue;
        }
        cover(a,b,I(lo(tl),hi(th)),I(max(0.,lo(zl)),hi(zh)));
        std::cout<<"PASS "<<action<<" "<<a<<" "<<b<<" "<<lowr<<" "<<rtop<<" "<<tl<<" "<<th<<" "<<zl<<" "<<zh<<" calls "<<calls<<" leaves "<<pass<<" nodes "<<nodes<<" skip "<<skip<<" worst "<<worst<<std::endl;
    }
}

#endif
