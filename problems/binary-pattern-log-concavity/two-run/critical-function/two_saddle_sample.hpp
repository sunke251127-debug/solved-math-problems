#pragma once
#include <array>
#include <cmath>
#include <limits>
#include <iostream>
#include <cassert>
#include <cstdint>
#include <cfenv>
#include <iomanip>
#include <algorithm>
#include <cstdlib>
#include <ctime>
#ifdef __FAST_MATH__
#error Strict arithmetic needed
#endif
namespace iso {
using F=long double;
constexpr F PI=3.141592653589793238462643383279502884L;
constexpr int freq=12, edge=69;
using std::abs;using std::max;using std::min;
struct Z {
    F x,y;
    Z(F a=0,F b=0):x(a),y(b){}
    Z operator-()const{return Z(-x,-y);}
};
inline Z operator+(Z a,Z b){return {a.x+b.x,a.y+b.y};}
inline Z operator-(Z a,Z b){return {a.x-b.x,a.y-b.y};}
inline Z operator*(Z a,Z b){return {a.x*b.x-a.y*b.y,a.x*b.y+a.y*b.x};}
inline Z operator*(Z a,F b){return {a.x*b,a.y*b};}
inline Z operator*(F a,Z b){return b*a;}
inline Z operator/(Z a,F b){return {a.x/b,a.y/b};}
inline F mag2(Z a){return a.x*a.x+a.y*a.y;}
inline Z sq(Z a){return {a.x*a.x-a.y*a.y,2*a.x*a.y};}
inline Z inv(Z a){F n=mag2(a);return {a.x/n,-a.y/n};}
inline Z operator/(Z a,Z b){return a*inv(b);}
inline F real(Z a,Z b){return a.x*b.x-a.y*b.y;}
inline F rt(F w){
    F t=std::sqrt(w);
    if(!(t>0&&abs(t*t-w)<3e-19L*w))std::abort();
    return t;
}
inline Z cr(Z w){
    F x=rt((rt(mag2(w))+w.x)*.5L);
    return {x,w.y/(2*x)};
}
template<int n>constexpr std::array<F,n> inverses(int delta,int scale){
    std::array<F,n> v={};
    for(int j=0;j<n;j++)v[j]=1.L/(delta+j*scale);
    return v;
}
template<int n>constexpr std::array<F,n> fact(int off=0){
    std::array<F,n> v={};
    F x=1;
    for(int j=1;j<=off;j++)x/=j;
    for(int j=0;j<n;j++){v[j]=x;x/=j+off+1;}
    return v;
}
// |x| <= 14 before scaling
inline Z exp2(Z x){
    Z v=x*(1.L/32);
    static constexpr auto a=fact<18>(2);
    Z u=a[17];
    for(int i=16;i>=0;--i)u=u*v+a[i];
    for(int i=0;i<5;i++){
        Z t=1+v*u;
        u=.5L*u+.25L*sq(t);
        v=2*v;
    }
    return u;
}
template<int N>inline Z elln(Z w,Z b,Z a){
    static constexpr auto t=inverses<N>(3,2);
    Z v=sq(w),s=t[N-1];
    for(int j=N-2;j>=0;--j)s=t[j]+v*s;
    return a-b*s;
}
inline Z ell(Z u){
    Z a=inv(2+u),w=u*a,b=2*w*sq(a);
    F m=mag2(w);
    if(m<.0001L)return elln<5>(w,b,a);
    if(m<.0025L)return elln<8>(w,b,a);
    if(m<.012L)return elln<11>(w,b,a);
    if(m<.04L)return elln<15>(w,b,a);
    assert(m<.10L);
    return elln<21>(w,b,a);
}
inline Z expZ(Z x){
    F m=max(abs(x.x),abs(x.y));
    int n=0;
    F v=1;
    while(m*v>.345L){v*=.5L;n++;}
    assert(n<=14);
    static constexpr auto a=fact<19>();
    Z u=x*v,z=a[18];
    for(int j=17;j>=0;j--)z=a[j]+u*z;
    while(n--)z=sq(z);
    return z;
}
inline F cs(F x){
    return expZ(Z(0,x)).x;
}
inline F node(int j,int n){return cs(PI*(j+.5L)/n);}
constexpr F Lcoff[]{
    0, 1.L/24,-1.L/2880,1.L/181440,-1.L/9676800,1.L/479001600,
    -691.L/(2730.L*12*479001600),7.L/(6.L*14*87178291200.L),
    -3617.L/(510.L*16*20922789888000.L),43867.L/(798.L*18*6402373705728000.L),
    -174611.L/(330.L*20*2432902008176640000.L)
};
struct Base{
    F H,t,alpha,G,b,u;
    F a[11];
    Base(F t,F H):H(H),t(t){
        F d=expZ(-t).x;
        alpha=t*d/(1-d);
        G=1+H/2;
        F p=1;
        for(int i=1;i<=10;i++){
            p=p*(H*H);a[i]=Lcoff[i]*p;G+=2*i*a[i];
        }
        b=t/2-G+alpha;
        u=2*H/((G-H)*(1-d));
    }
};
struct Knot{
    Z B,C,z,Y1,Y2,T,T1,C0,c1,Qinv,Y;
    F h,hh;
    Knot(const Base &p,F q,int j){
        h=F(j)/freq; hh=h*h;
        z=Z(0,q*h);
        B=ell(-z);
        Z W=0,U=0;
        for(int i=1;i<=20;i++){
           W=W+U;
           U=1+(1-z)*U;
           if(i%2==0)B=B-p.a[i/2]*W;
        }
        Z Tlog1=p.G+z*B;
        T1=Tlog1*(1+z*Tlog1*exp2(z*Tlog1));
        T=1+z*T1;
        Z y=p.t*z,w=exp2(y);
        c1=-p.alpha*(1+y*w);
        C0=1+z*c1;
        C=-p.alpha*p.t*w-sq(c1)*ell(z*c1);
        Qinv=inv(T*C0);
        Z Z1=p.b-z*(B+C);
        Y2=4*sq(Z1)*exp2(2*z*Z1)-2*(B+C);
        Y1=2*p.b+z*Y2;
        Y=z*Y1;
    }
};
using Vec=std::array<F,12>;
inline Vec init(){
    Vec a{};
    for(int j=0;j<4;j++)a[j*3]=.5L;
    return a;
}
inline void add(Vec&a,F e,const Base&p,const Knot&w){
    F f=1-e*e;
    Z S=cr(1+f*w.Y);
    Z U=inv(1+S);
    Z B1=(1-e)*w.Y1*U;
    Z L=(1-e)*(w.Y2-(p.b*f)*w.Y1*U)*U-sq(B1)*ell(w.z*B1);
    Z Phi=2*w.B+w.C+L;
    Z phi=w.hh*Phi;
    if(phi.x>51)return;
    Z P=expZ(-phi)*inv(S);
    Z alpha=1+w.z*B1;
    Z d=w.T1*(1+w.T)+sq(w.T)*(w.c1+w.C0*B1);
    Z Rinv=inv(1+w.z*d);
    Z c=(w.hh*.5L)*sq(d)*Rinv,l=(.5L*w.h)*d*(1+Rinv);
    l=Z(-l.y,l.x);
    Z un=P*alpha;
    F delta=p.u*e/(1+e+p.u*e);
    Z mark=P*(alpha+delta*(w.Qinv-alpha));
    Z amp[4]={mark,w.T*mark,w.T*un,sq(w.T)*un};
    for(int i=0;i<4;i++){
        a[3*i]+=amp[i].x;
        a[3*i+1]+=real(amp[i],c);
        a[3*i+2]+=real(amp[i],l);
    }
}
inline void finish(Vec&a){for(F&x:a)x/=freq;}
inline Vec evaluate(F t,F H,F e,F q){
    Base p(t,H); Vec a=init();
    for(int j=1;j<=edge;j++){
        Knot w(p,q,j);
        add(a,e,p,w);
    }
    finish(a);
    return a;
}
inline F result(const Vec&a,int m,F q){
   F c=a[3*m+1]/a[3*m],l=a[3*m+2]/a[3*m];
   return (m?1+q*q:1)*(2*c-q*q*c*c+l*l);
}
}
