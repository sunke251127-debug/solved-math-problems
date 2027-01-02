#pragma once
#include <array>
#include <cassert>
#include <algorithm>
#include <cmath>
#include <cstdlib>
#include <cfenv>
#include <iomanip>
#include <iostream>
#include <limits>
#ifdef __FAST_MATH__
#error Requires strict floating point.
#endif

namespace disk {
using std::abs;using std::max;using std::min;
struct Split{};
inline void check(bool val){if(!val)throw Split{};}
constexpr double err=0x1p-43;
inline double norm(double a,double b){
    double s=a*a+b*b,u=std::sqrt(s);
    check(u>=0&&u<1e12&&abs(u*u-s)<=1e-14*(1e-18+s));
    return u;
}
struct D{
    double a,b,r;
    D(double x=0,double y=0,double R=0):a(x),b(y),r(R){}
    double mag()const{return norm(a,b)+r+err*(1+abs(a)+abs(b)+r);}
    double inf()const{return norm(a,b)-r-err*(1+abs(a)+abs(b)+r);}
    double re()const{return a-r-err*(1+abs(a)+r);}
    D point()const{return D(a,b);}
    D pad(double t)const{return D(a,b,r+t+err*(1+r+t));}
};
inline D operator+(D x,D y){
    double a=x.a+y.a,b=x.b+y.b,u=x.r+y.r;
    return {a,b,u+err*(1+abs(a)+abs(b)+u)};
}
inline D operator-(D x){return {-x.a,-x.b,x.r};}
inline D operator-(D x,D y){return x+(-y);}
inline D operator*(D x,D y){
    double a=x.a*y.a-x.b*y.b,b=x.a*y.b+x.b*y.a;
    double u=norm(x.a,x.b)*y.r+norm(y.a,y.b)*x.r+x.r*y.r;
    return {a,b,u+err*(1+abs(a)+abs(b)+u+x.r+y.r)};
}
inline D operator*(double x,D y){return {x*y.a,x*y.b,abs(x)*y.r+err*(1+abs(x)*(abs(y.a)+abs(y.b)+y.r))};}
inline D operator/(D x,double y){check(abs(y)>=.001);return (1/y)*x;}
inline D inv(D x){
    double v=x.inf();
    check(v>.0001);
    double m=x.a*x.a+x.b*x.b;
    D q(x.a/m,-x.b/m);
    // validate the inverse at the center, then the variation on the disk.
    return q.pad(((1-q*x.point()).mag()+x.r*q.mag())/v);
}
inline D operator/(D x,D y){return x*inv(y);}
inline D cr(D x){
    double v=x.re();check(v>.0001);
    double a=std::sqrt((x.a+norm(x.a,x.b))/2);
    check(a>.005);
    D d(a,x.b/(2*a));
    return d.pad((x-d*d).mag()/(a+v/max(1.,x.mag())));
}
inline D sq(D x){return x*x;}
inline D powN(D x,int n){
    D y=1;
    for(;n>0;n>>=1,x=x*x)if(n&1)y=y*x;
    return y;
}
inline D expD(D x){
    // evaluate the center only, then use |exp(w)-1|<=exp(r)-1.
    check(abs(x.a)<23&&abs(x.b)<23&&x.r<.85);
    D u=x.point()/32,w=1;
    for(int j=17;j>0;j--)w=1+u*w/j;
    w=powN(w.pad(1e-15),32);
    return w.pad(w.mag()*x.r*(1+x.r/(2*(1-x.r/3))));
}
inline D logD(D x){
    double b=x.re();check(b>.0001);
    D z=x.point();
    D t=(z-1)/(z+1);
    check(t.mag()<=.70);
    int n=t.mag()<.20?11:t.mag()<.4?19:50;
    D w=0,t2=sq(t);
    for(int j=n-1;j>=0;j--)w=1./(2*j+1)+t2*w;
    return (2*t*w).pad(1e-12+x.r/b);
}
inline D ell(D x){
   // (x-log(1+x))/x^2
   D a=inv(2+x),v=x*a;
   double p=v.mag();check(p<=.52);
   int n=p<.05?4:p<.23?8:18;
   D u(0,0,1e-10),v2=sq(v);
   for(int j=n-1;j>=0;j--)u=1./(2*j+3)+u*v2;
   return (a-2*x*a*a*a*u).pad(1e-9);
}
struct Box{
    double l,h;
    double rad()const{return .5*(h-l);}
    double mid()const{return .5*(l+h);}
    D val()const{return {mid(),0,rad()+1e-14};}
};
}
