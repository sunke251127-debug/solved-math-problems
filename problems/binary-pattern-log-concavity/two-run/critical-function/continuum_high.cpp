// C++17. Run with IEEE binary64, round-to-nearest, no fast math, no contraction.
// Interval certificate for r >= 36 in the limiting continuum problem.
// Every range used in a successful leaf is checked anew; no stored data.
// g++ -O3 -std=c++17 -ffp-contract=off -fno-fast-math continuum_high.cpp -o continuum_high
#include <algorithm>
#include <cmath>
#include <limits>
#include <iostream>
#include <cassert>
#include <cfenv>
#include <stdexcept>
#include <cstdint>
#include <cstdlib>
using std::min; using std::max; using std::abs;
#ifdef __FAST_MATH__
#error This checker requires strict floating-point arithmetic.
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
// z = a + i b y + c y^2 + i d y^3 = x + i h y
struct J{
    I a,b,c,d,x,h;
    J(I A,I B,I C,I D):a(A),b(B),c(C),d(D),x(A+w*C),h(B+w*D){}
    J(I A,I B,I C,I D,I X,I H):J(A,B,C,D){
        x=meet(x,X); h=meet(h,H);
        if(w.l>0){c=meet(c,(x-a)/w); d=meet(d,(h-b)/w);}
    }
    I norm2()const{return (a+x)*c+sq(h);}
    I norm()const{return meet(sq(a)+w*norm2(),sq(x)+w*sq(h));}
};
inline J operator+(J f,J g){return {f.a+g.a,f.b+g.b,f.c+g.c,f.d+g.d,f.x+g.x,f.h+g.h};}
inline J operator*(I t,J g){return {t*g.a,t*g.b,t*g.c,t*g.d,t*g.x,t*g.h};}
inline J operator*(J f,J g){
    return {f.a*g.a,f.a*g.b+f.b*g.a,
        f.c*g.x+f.a*g.c-f.h*g.h, f.d*g.x+f.b*g.c+f.c*g.h+f.a*g.d,
        f.x*g.x-w*f.h*g.h,f.x*g.h+f.h*g.x};
}
inline J inverse(J z){
    I n=z.norm(),a=1/z.a,b=-z.b/sq(z.a);
    I c=(z.c-a*z.norm2())/n, d=(-z.d-b*z.norm2())/n;
    return {a,b,c,d,z.x/n,-z.h/n};
}
inline J root(J z){
    I n=rt(z.norm()),x=rt((n+z.x)/2);
    I a=rt(z.a),b=z.b/(2*a),c=(z.norm2()/(n+z.a)+z.c)/(2*(x+a));
    I d=(z.d-2*b*c)/(2*x);
    return {a,b,c,d,x,z.h/(2*x)};
}
inline J wave(I t){
    Trig m=trig(t*y);
    return {1,t,-sq(t)*m.c,t*sq(t)*m.d,m.e,t*m.s};
}

struct Stats{
    I P,F,X,Y,Ar,Ai;
};
Stats stats(I t,I alpha,I beta,bool far){
    J U(1,I(-1e-8,0),I(0,1e-8),I(0,1e-8)), E(I(0,1e-8),I(0,1e-8),I(-1e-7,0),I(-1e-6,1e-6));
    if(!far){
        Trig h=trig(t*y);
        U=J(1,-alpha,alpha*t*h.c,-alpha*sq(t)*h.d,1+w*alpha*t*h.c,-alpha*h.s);
        E=beta*J(1,t,-sq(t)*h.c,t*sq(t)*h.d,h.e,t*h.s);
    }
    I m=1/(1+w);
    J T(1,1,-m,-m,m,m);
    J Q=U*T;
    Q.a=1;
    Q.b=1+U.b;
    if(!far){
       Q.c=meet(Q.c,{-hi(sq(t).h/6),0});
       Q.d=meet(Q.d,{-hi((sq(t)*t).h/24),0});
    }
    J D=(1/(1+beta))*(Q*Q+E);
    D.a=1;
    J B=root(D);
    B.a=1;
    I aa=1/(1+rt(1+beta));
    J S=aa*Q+(1-aa)*B;
    S.a=1;
    I rho2=(sq(aa*Q.x-(1-aa)*B.x)+w*sq(aa*Q.h-(1-aa)*B.h))/S.norm();
    check(rho2.h<=.36);
    J A=S*inverse(B);
    J R=S*T;
    R.a=1;
    I n=meet(R.norm(),I(0,m.h));
    I p=R.norm2();
    if(w.l>0)p=meet(p,(n-1)/w);
    I P=lograte(n,p);
    P.l=max(P.l,lo(.4));
    check(P.l<=P.h);
    check(P.h<6);
    J O=R*wave(-R.b);
    check(O.x.l>.12);
    I v=O.d/O.x;
    I F=v*aratio(v*w*y);
    // Q=-(R-1)^2/(2 R) = 1 - (R+1/R)/2. X+i*y*Y = Q/y^2.
    I X=((sq(R.h)-w*sq(R.c))*R.x-2*w*R.c*sq(R.h))/(2*n);
    X=meet(X,(-R.c*(n+1)+p)/(2*n));
    I Y=-R.h*p/(2*n);
    check((sq(X)+w*sq(Y)).h<=900 && A.norm().h<=36 && n.l>=.04);
    return {P,F,X,Y,A.x,A.h};
}
inline Stats unite(Stats a,Stats b){
    return {hull(a.P,b.P),hull(a.F,b.F),hull(a.X,b.X),hull(a.Y,b.Y),
            hull(a.Ar,b.Ar),hull(a.Ai,b.Ai)};
}
inline I integrand(Stats h,I Y,I V){
    // independent hulls over all r such that y=v/sqrt(r) belongs to this cell
    I z=sq(Y), u=sq(V);
    I phase=.75+u*h.F-z*I(0,2)/3;
    I angle=phase*Y;
    I f=I(1,hi(1+.52/36));
    I scale=meet(I(.52)-I(-1e-15,1e-15),I(.51,.53));
    I X=f*u*h.X-scale, D=f*u*h.Y;
    I a=X*h.Ar-z*D*h.Ai, b=X*h.Ai+D*h.Ar;
    I low;
    if(mag(angle)>3.14){
        low=I(-mag(a)-mag(Y*b),mag(a)+mag(Y*b));
    }else{
        Trig R=trig(angle);
        I c=meet(R.e,1-sq(angle)*R.c);
        low=a*c-z*b*phase*R.s;
    }
    return low*eminus(h.P*u)*hull(1,1/(1+z));
}
static long long tests=0, leaves=0;
static double minscore=1000;
static int ny=144,nv=240;

double certify(I t,I lambda,bool far){
    ++tests;
    I a=eminus(I(t.l)),b=eminus(I(t.h));
    I alpha=hull(t.l*a/(1-a),t.h*b/(1-b));
    I beta=4*lambda*hull(sq(I(t.l))*a/sq(1-a),sq(I(t.h))*b/sq(1-b));
    static Stats data[2048]; static I lefts[2048],rights[2048];
    I y0=I(18)/25;
    for(int j=0;j<ny;++j){
        lefts[j]=y0*j/ny;rights[j]=y0*(j+1)/ny;
        y=I(max(0.,lefts[j].l),rights[j].h); w=sq(y);
        data[j]=stats(t,alpha,beta,far);
    }
    I total=0;
    const int group=ny/12;
    for(int i=0;i<nv;++i){
        I V=I(6)*I(i,i+1)/nv;
        double score=V.h>=lo(4.32)?0:1e10;
        int top=ny-1;
        while(top>=0 && lefts[top].l>hi(V.h/6))--top;
        for(int j=0;j<=top;j+=group){
            int k=min(j+group-1,top);
            Stats h=data[j];for(int s=j+1;s<=k;++s)h=unite(h,data[s]);
            I Y(max(0.,lefts[j].l),rights[k].h);
            I v=integrand(h,Y,V);
            check(std::isfinite(v.l));
            score=min(score,v.l);
        }
        total=total+score;
    }
    return (total*6/nv).l;
}
double leaf(I t,I l,bool far=false){
    try{return certify(t,l,far);}catch(Split&){return -9999;}
}
void box(I t,I l,int depth=0){
    double s=leaf(t,l);
    if(s==-9999 && depth>=13 && ny<=684){ny*=2; s=leaf(t,l);ny/=2;}
    if(s>.04){++leaves; minscore=min(s,minscore);return;}
    if(depth>30){
        std::cerr<<"unresolved "<<t.l<<" "<<t.h<<" "<<l.l<<" "<<l.h<<" "<<s<<"\n";std::exit(1);
    }
    if(t.h-t.l>(l.h-l.l)*max(1.,t.l/2)){
        double b=(t.l+t.h)/2;
        box({t.l,b},l,depth+1);box({b,t.h},l,depth+1);
    }else{
        double b=(l.l+l.h)/2;
        box(t,{l.l,b},depth+1);box(t,{b,l.h},depth+1);
    }
}
int main(int argc,char**argv){
    static_assert(std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits==53,"IEEE binary64");
    if(std::fegetround()!=FE_TONEAREST)return 2;
    if(argc>=3){ny=std::atoi(argv[1]);nv=std::atoi(argv[2]);}
    if(ny<12||ny>2048||ny%12||nv<10||nv>10000)return 2;
    if(argc==4){
        double step=std::atof(argv[3]);
        for(double a: {.4,.6,1.,2.,3.,4.,5.,6.,7.,8.,9.,10.,12.,15.,20.,30.}){
            std::cout<<a;
            for(double b:{0.,.25,.75,1.14})std::cout<<" "<<leaf({a,a+step},{max(0.,b-step),b});
            std::cout<<"\n";
        }
        std::cout<<"far "<<leaf(32,{0,1.141},true)<<"\n";
        return 0;
    }
    int start=0,end=31;
    if(argc==5){start=std::atoi(argv[3]);end=std::atoi(argv[4]);}
    if(start<0 || start>end || end>31) return 2;
    I L={0,hi(1.14)};
    for(int i=start;i<=end;++i){
        box({i?double(i):lo(.4),double(i+1)},L);
        std::cout<<"panel "<<i<<" cumulative "<<tests<<" leaves "<<leaves<<" lower "<<minscore<<std::endl;
    }
    double f=leaf(32,L,true);if(f<=.04)return 1;
    std::cout<<"checked "<<start<<".."<<end<<" far "<<f<<std::endl;
}
