#pragma once
#define TIP_BODY
#include "window_high.cpp"
#undef TIP_BODY
#include <utility>
// Interval kernel for the two roots at small tilt, 18-integrals.md.
// D is a value with its t derivative in the small-t build.
// Weight carries the value and the logarithmic weight derivative.
namespace shallow {
using namespace std;
#ifdef DT
constexpr bool dt=true;
#else
constexpr bool dt=false;
#endif
static I u,q;
static I sym(double r){return {-r,r};}
static I sqr0(I x){I y=sq(x);y.l=max(y.l,0.);return y;}
static I sqrt0(I x){
    check(x.h>=0);
    if(x.l>1e-10)return rt(x);
    return I(0,rt(I(x.h+1e-10)).h);
}
static I ex(I x){
    if(x.h<=0)return eminus(-x);
    if(x.h>38){I v=ex(x/4);return sqr0(sqr0(v));}
    if(x.l>=0)return 1/eminus(x);
    return I(eminus(I(-x.l)).l,(1/eminus(I(x.h))).h);
}
static I smoothExp(I x){
    check(x.l>=-200 && x.h<=200);
    I a=x/256;
    if(x.l>=.1||x.h<=-.1)return x.l>0?(ex(x)-1)/x:(1-ex(x))/(-x);
    I f=1;
    for(int k=18;k>=2;--k)f=1+f*a/k;
    f=f+sym(2e-16);
    for(int i=0;i<8;i++){f=f*(1+a*f/2);a=2*a;}
    return f;
}
struct D{
    I x,d;
    D(double a=0.):x(a),d(0){}
    D(I a,I b=0):x(a),d(dt?b:I(0)){}
};
inline D operator+(D a,D b){return D(a.x+b.x,dt?a.d+b.d:I(0));}
inline D operator-(D a,D b){return D(a.x-b.x,dt?a.d-b.d:I(0));}
inline D operator-(D a){return D(-a.x,-a.d);}
inline D operator*(D a,D b){return D(a.x*b.x,dt?a.d*b.x+a.x*b.d:I(0));}
inline D operator/(D a,D b){I v=a.x/b.x;return D(v,dt?(a.d-v*b.d)/b.x:I(0));}
inline D dsq(D a){return D(sqr0(a.x),dt?2*a.x*a.d:I(0));}
inline D dexp(D a){I t=ex(a.x);return D(t,dt?t*a.d:I(0));}
inline D drel(D a){
    I t(smoothExp(a.x.l).l,smoothExp(a.x.h).h);
    return D(t, dt?a.d*I(0,max(1.,t.h)):I(0));
}
inline D rebox(D a,I v){return D(meet(a.x,v),a.d);}
inline D spread(D a,double s){return D(a.x+sym(s),a.d+sym(s));}
struct T {
    D c,s,l;
    T(D y){
        I x=q*y.x;
        Trig t=trig(x);
        c=D(t.e,dt?(-u*y.x*t.s*y.d):I(0));
        s=D(t.s,dt?(y.d*u*y.x*I(-.334,.334)):I(0));
        l=D(t.c,dt?(y.d*u*y.x*I(-.084,.084)):I(0));
    }
};
// x + i q y
struct Z{
    D x,y;
    explicit Z(D a=0,D b=0):x(a),y(b){}
};
inline Z operator+(Z a,Z b){return Z(a.x+b.x,a.y+b.y);}
inline Z operator-(Z a,Z b){return Z(a.x-b.x,a.y-b.y);}
inline Z operator-(Z a){return Z(-a.x,-a.y);}
inline Z operator*(Z a,Z b){return Z(a.x*b.x-u*a.y*b.y,a.x*b.y+a.y*b.x);}
inline Z operator*(D a,Z b){return Z(a*b.x,a*b.y);}
inline Z operator*(I a,Z b){return Z(D(a)*b.x,D(a)*b.y);}
inline Z operator*(int a,Z b){return D(double(a))*b;}
inline Z zsq(Z a){return Z(dsq(a.x)-u*dsq(a.y),2*a.x*a.y);}
inline Z ze(Z a){T t(a.y);return dexp(a.x)*Z(t.c,a.y*t.s);}
// x + i y/q
struct W{
    D x,y;
    explicit W(D a=0,D b=0):x(a),y(b){}
};
inline W operator+(W a,W b){return W(a.x+b.x,a.y+b.y);}
inline W operator-(W a,W b){return W(a.x-b.x,a.y-b.y);}
inline W operator*(D a,W b){return W(a*b.x,a*b.y);}
inline W operator*(I a,W b){return D(a)*b;}
inline W operator*(Z a,W b){return W(a.x*b.x-a.y*b.y,a.x*b.y+u*a.y*b.x);}
inline W lower(Z a){return W(a.x,u*a.y);}
inline D dot(Z a,W b){return a.x*b.x-a.y*b.y;}
struct Weight{D x,d;};
inline Weight operator+(Weight a,Weight b){return {a.x+b.x,a.d+b.d};}
inline Weight operator-(Weight a,Weight b){return {a.x-b.x,a.d-b.d};}
inline Weight operator*(Weight a,Weight b){return {a.x*b.x,a.x*b.d+a.d*b.x};}
inline Weight operator*(D a,Weight b){return {a*b.x,a*b.d};}
inline Weight operator/(Weight a,Weight b){
    auto x=a.x/b.x;return {x,(a.d-x*b.d)/b.x};
}
struct ZW{Z x,d;};
inline ZW operator+(ZW a,ZW b){return {a.x+b.x,a.d+b.d};}
inline ZW operator*(ZW a,ZW b){return {a.x*b.x,a.x*b.d+a.d*b.x};}
inline ZW operator*(Z a,ZW b){return {a*b.x,a*b.d};}
inline ZW operator*(Weight a,ZW b){return {a.x*b.x,a.x*b.d+a.d*b.x};}
struct WW{W x,d;};
inline WW operator+(WW a,WW b){return {a.x+b.x,a.d+b.d};}
inline WW operator*(Weight a,WW b){return {a.x*b.x,a.x*b.d+a.d*b.x};}
inline WW operator*(Z a,WW b){return {a*b.x,a*b.d};}
inline WW operator*(ZW a,WW b){return {a.x*b.x,a.x*b.d+a.d*b.x};}
inline Weight dot(ZW a,WW b){return {dot(a.x,b.x),dot(a.x,b.d)+dot(a.d,b.x)};}
inline Weight component(ZW a){return {a.x.x,a.d.x};}
inline WW lower(ZW a){return {lower(a.x),lower(a.d)};}
inline Weight err(Weight w,double r){return {spread(w.x,r),spread(w.d,r)};}
inline I s0(I x){
    if(x.l<1.e-7){
        check(x.h<.25);
        return 1+x/2+sq(x)*I(.08,.084);
    }
    return x/(1-eminus(x));
}
struct Param {
    int p;
    D t,H,G,om,B,F;
    D M[21];
    Weight nu;
    I y,e,ratio,E[3],rat[3],pow2,mu,rho;
    Param(int p0,I t0,I y0,I u0):p(p0),t(t0,1),H(t/p),y(y0){
        u=u0;q=sqrt0(u);e=meet(y*u/(1+u),I(0,.08));
        D S(0);
        for(int i=1;i<=p;i++){
            I a=I(i)/p-.5;
            D D0=dexp(-t*a),z=D0;
            S=S+D0;
            for(int j=1;j<=20;j++){z=a*z;M[j]=M[j]+z;}
        }
        F=S/p;
        for(int j=1;j<=20;j++) M[j]=M[j]/S;
        D pow(1);
        for(int j=1;j<=20;j++){pow=t*pow;M[j]=pow*M[j];}
        B=-M[1];
        I G1=s0(H.x.l),G2=s0(H.x.h);
        G=D(I(G1.l,G2.h),H.d*(.5+H.x*I(0,.167)));
        I w1=(G1-H.x.l)*G1,w2=(G2-H.x.h)*G2;
        om=D(I(w2.l,w1.h),-H.x*H.d*I(0,.167));
        D w=2*dexp(t/2)/(p*F);
        nu.x=(e*w)/(1+e+e*w);
        nu.d=-(1-e)/2*nu.x*(1-nu.x);
        I z=sq(e);
        ratio=1+z*(I(1)/3+z*(I(1)/5+z*(I(1)/7+z/(9*(1-z))*I(0,1))));
        pow2=(1+e)/(1-e);
        for(int i=0;i<3;i++){
            rat[i]=1+(i-1)*u/(1+u);
            E[i]=meet(eminus(2*y*ratio*rat[i]),I(0,1));
        }
        rho=4*E[1]/(sq(1+E[1])-z*sq(1-E[1]));
        if(y.l>=1)mu=y*(1+E[1])/(1-E[1])-z;
    }
};

struct Knot{
    I h,h2;
    Z beta,T0,tm,carry,Zc,raw,L,C,WWc; // centered complex quantities
    D Rr,Ri;
    ZW P,posit[2];
    WW c0,c1;
    WW negamp[2][3];
    Z before[3];
    static I sinc2(I x){
        check(x.l>=-1.e-10&&x.h<3.15);
        return {trig(x.h).s.l,trig(max(0.,x.l)).s.h};
    }
    // log of T, after subtracting the mean and dividing by u
    Z center(const Param&p){
        auto &om=p.om;
        I a=p.H.x*q*h/2;
        I S=sqr0(sinc2(a));
        I f=om.x*h2*S,x=u*f;
        I y0=I((I(x.l)/(2+I(x.l))).l,(I(x.h)/(2+I(x.h))).h);
        I z=sqr0(y0);
        I L0=2/(2+x)*(1+z*(I(1)/3+z*(I(1)/5+I(0,1)*z/(7*(1-z)))));
        I X=-f*L0/2;
        I c=p.G.x-p.H.x/2;
        I inner=I(S.l,1)/3*I((1/(1+u*om.x*h2)).l,1);
        I Y=-c*om.x*h*h2*inner;
        if(!dt)return Z(X,Y);
        I r1=I(mag(p.H.d))*p.H.x*.167;
        I ds=I(mag(p.H.d))*p.H.x*u*h2/6;
        I di=(ds+u*h2*r1)/3;
        I rx=h2*(r1+ds)/2;
        I ry=h2*h*((c+1)*r1/3+c*di);
        return Z(D(X,sym(mag(rx))),D(Y,sym(mag(ry))));
    }
    Z unit(const Param&p){
        D X=-p.M[2]/2,Y=-p.M[3]/6;
        D power=1;
        I a=-u*h2; // sign reversed by even-pair steps
        for(int i=4;i<=18;i+=2){
            power=power*a/((i-1)*i);
            X=X-power*p.M[i]/2;
            Y=Y-power*p.M[i+1]/(2*(i+1));
        }
        I xt=I(mag(power.x))*u*h2/(2*19*20);
        I et=xt*mag(p.M[20].x);

        X=X+D(sym(et.h),sym(1e-18));
        Y=Y+D(sym((et*p.t.x/42).h),sym(1e-18));
        return Z(h2*X,h*h2*Y);
    }
    void init(const Param&p){
        D a=p.t/2;
        beta=center(p);
        T0=ze(u*beta+Z(0,h*p.G));
        tm=ze(Z(0,-a*h));
        carry=ze(beta);
        Z Tn=unit(p);
        I e=p.e,e2=sqr0(e);
        D V0=-p.B*h;
        Z vv=u*Tn+Z(0,V0); // U - 1
        vv.x=rebox(vv.x,I(-2,0));
#ifdef GREATER_T
        vv.y=rebox(vv.y,sym((a.x*h).h));
        if(q.l>1e-10)vv.y=rebox(vv.y,sym((1/I(q.l)).h));
#endif
        I cn[15];cn[0]=1;cn[1]=-e2;
        for(int i=1;i<14;i++)cn[i+1]=-e2*((2*i+1)*cn[i]+i*cn[i-1])/(i+1);
        Z P1,P2;
        for(int i=14;i>=2;i--){
            P1=Z(cn[i],0)+vv*P1;
            P2=Z(cn[i]/(i+1),0)+vv*P2;
        }
        // use P1 = c_2+c_3 v+... and P2 = c_2/3+...
        I E0=1;
        for(int i=0;i<15;i++)E0=E0*e.h;
        I er=E0*8192/.83;
        I M=I(mag(vv.y.x));
        D tail(sym(mag(er)),sym(mag(er*16)));
        Z err(tail,D(sym(mag(er*9*M)),sym(mag(er*1024*(1+M)))));
        P1=P1+err; P2=P2+err;
        Z r2=Z(u*dsq(Tn.x)-dsq(vv.y),2*Tn.x*vv.y); // v^2/u
        Z Cr=cn[1]*Tn+r2*P1;
        C=Z(1,cn[1]*V0)+u*Cr;
        Zc=Tn+r2*(Z(cn[1]/2,0)+vv*P2);
#ifdef GREATER_T
        Zc.x=rebox(Zc.x,I((-I(.53)*sqr0(a.x*h)).l,0));
        if(u.l>1e-12)Zc.x=rebox(Zc.x,I((-I(2.007)/u.l).l,0));
#endif
        raw=Z(0,V0)+u*Zc; // delta/e
#ifdef GREATER_T
        raw.x=rebox(raw.x,I(-2.007,0));
        raw.y=rebox(raw.y,sym((1.02*a.x*h).h));
        if(q.l>1e-10)raw.y=rebox(raw.y,sym((I(1.02)/q.l).h));
#endif
        // W=(1-U C)/2 = D(delta)/e.
        Z W1=D(-.5)*(Tn+Cr+Z(cn[1],0)*r2+vv*r2*P1);
        WWc=Z(0,-(1-e2)*V0/2)+u*W1;
        L=I(.5)*(1-e2)*(Z(1,0)-zsq(C));
        // Raw exponent of one step: Rr*u + i q Ri
        Rr=beta.x+e*Zc.x;
        Ri=h*(p.G+a)+u*beta.y+e*raw.y;
        I Y=p.y/(1+u);
        P={C*ze(beta+e*Zc),Z()}; // r e (Z+i b theta) = e Zc
        P.d=P.x*(L+Y*WWc);
        ZW add1={ze(e*raw),Z()};
        add1.d=e*add1.x*WWc;
        posit[0]=P*add1;
        posit[1]=P*(Weight{1-p.nu.x,-p.nu.d}*add1+p.nu*ZW{tm,Z()});
        // C_i = Real positive amplitude times (R^i-1)/u
        T tr(Ri);
        D rm=dexp(-u*Rr),rp=dexp(u*Rr);
        D Gx=dsq(Ri)*tr.l;
        D ly=Ri*tr.s;
        W f(Rr*drel(u*Rr)*tr.c-Gx,ly*rp);
        W w0(W1.x,WWc.y);
        Z inv=rm*Z(tr.c,-ly);
        Z Ci=D(-.5)*inv*Z(u*dsq(f.x)-dsq(f.y),2*f.x*f.y);
        W Li=D(.5)*((Z(1)+inv)*f);
        c0={lower(Ci),-e*(WWc*Li)};
        c1={Li,e*((Z(1)-u*Ci)*w0)};
        // common phase is held fixed when differentiating w.r.t. weight
        Z base=carry*C*ze(Z(0,Y*p.B*h));
        Z ti=T0*ze(Z(0,a*h));
        before[0]=base*ze(-u*beta-Z(0,(p.G+a)*h));before[1]=base;before[2]=base*ti;
        for(int i=0;i<3;i++){
           I g=p.rat[i],yi=p.y*g,zi=yi-e;
           D x=yi*raw.x,y=yi*raw.y;
           D f1=dexp(x),f2=dexp(-x);
           D ch=(f1+f2)/2,sh=(f1-f2)/2;
           D sr=(drel(x)+drel(-x))/2;
           T ty(y);
           W hyp(g*Zc.x*sr*ty.c,g*raw.y*ty.s*ch);
           Z hypc(ch*ty.c,sh*ty.s*y);
           WW co{D(-2)*hyp,D(-2)*g*(hypc*w0)};
           negamp[0][i]=co;
           Z m1=p.pow2*ze(-zi*raw),m2=ze(zi*raw);
           ZW exs={tm*(m1+m2),tm*((zi*WWc)*(m2-m1)-e*m1)};
           D b0=wmark(p);
           Weight bwt{-b0,(1-e)/2*b0*(1-p.nu.x)};
           negamp[1][i]=Weight{1-p.nu.x,-p.nu.d}*co+bwt*lower(exs);
        }
    }
    D wmark(const Param&p){
        D w=2*dexp(p.t/2)/(p.p*p.F);
        return w/((1+u)*(1+p.e+p.e*w));
    }
    Knot(const Param&p,I freq):h(freq),h2(sqr0(h)){init(p);}
};

struct Total{
    Weight jp,C,L,F[3];
    void add(const Knot& k,int j){
       int m[]={0,1,1,2};
       int b=(j<2)?1:0;
       Z w=j==3?zsq(k.T0):(j?k.T0:Z(1));
       ZW A=w*k.posit[b];
       jp=jp+component(A);
       C=C+dot(A,k.c0);
       L=L+dot(A,k.c1);
       for(int i=0;i<3;i++){
           Z z=w*k.before[i];
           F[i]=F[i]+dot(ZW{z,z*k.L},k.negamp[b][i]);
       }
    }
};
inline ostream& operator<<(ostream&o,I a){return o<<"["<<a.l<<","<<a.h<<"]";}
inline ostream& operator<<(ostream&o,D a){o<<a.x;if(dt)o<<"d"<<a.d;return o;}
inline ostream& operator<<(ostream&o,Weight a){return o<<a.x<<" "<<a.d;}
struct Result{
    Weight plus,gap,lc[3]; D slope,even; bool goodEven=true;
    Result(const Param&p,int j,Total&t,D sf,I prec,bool show){
       I a=p.y,z=p.e;
       Weight one={1,0};
       Weight P=err(sf*t.jp,prec.h),C=err(sf*t.C,prec.h),L=err(sf*t.L,prec.h);
       if(show)cerr<<"J "<<P<<" C "<<C<<" L "<<L<<"\n";
       check(P.x.x.l>0); C=C/P; L=L/P;
       D b=1+(j?u:I(0));
       plus=b*(D(2)*C-u*(C*C-L*L));
       Weight r[3];
       D evenSum=0;
       D eh[3];
       for(int i=0;i<3;i++){
           Weight jp=P*(one+u*(D(i-1)*L-C*Weight{double(i==1?0:1),0}));
           Weight nl=err((dt?sf:sf*p.E[i])*t.F[i],prec.h);
           if(show)cerr<<"n "<<i<<" "<<nl<<" p "<<jp<<"\n";
           check(jp.x.x.l>0);
           lc[i]=nl/jp;
           I E=p.E[i],ei=a*p.rat[i];
           I X;
           if(i==1){
               auto v=[&](double a1,double b){
                   if(a1<.001)return I((I(.5)/b-a1).l,(I(.5)/b).h);
                   I w=eminus(2*I(a1)*b);return a1*w/(1-w);
               };
               X=I(v(a.h,p.ratio.h).l,v(a.l,p.ratio.l).h);
           }else X=a*E/(1+E);
           I dX=(a.l<.01&&i==1)?I(0,1):ei/(1+(i==1?-E:E));
           if(i==1)dX=a+X;
           if(!dt)X=i==1?dX:a/(1+E);
           r[i]=X*Weight{lc[i].x,lc[i].d+dX*lc[i].x};
           I vec=a*lc[i].x.x;
           if((1+u*vec).l<=0)goodEven=false;
           I bound=dt?-vec-I(1)/u.h:-vec-E/I(u.h);
           eh[i]=I(0,((dt?E:I(1))*max(0.,bound.h)).h);
       }
       check((one-u*r[1]).x.x.l>0);
       Weight fac=(r[0]+r[2]+D(2)*r[1]+u*(r[0]*r[2]-r[1]*r[1]))/((one-u*r[1])*(one-u*r[1]));
       Weight rho={p.rho,p.mu*p.rho*(1-p.rho)};
       gap=plus-Weight{(1+u)/(1+2*u),0}+(j==0?rho:Weight{})-(Weight{b,0}-u*plus)*fac;
       slope=(p.mu*(1-p.rho)-(dt?0:.5))*gap.x-gap.d;
       check((1-u*eh[1]).x.l>0);
       D eb=(eh[0]+eh[2]+2*eh[1]+u*eh[0]*eh[2])/dsq(1-u*eh[1]);
       even=plus.x-(1+u)/(1+2*u)-(b-u*plus.x)*eb;
    }
};
}
