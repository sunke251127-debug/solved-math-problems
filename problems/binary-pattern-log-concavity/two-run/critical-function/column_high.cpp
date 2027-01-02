// C++17. Run with IEEE binary64, round-to-nearest, no fast math, no contraction.
// Interval certificate for r >= 48, p>=24, tilt >=0.4, dimensionless weight <=1.57.
// Every range used in a successful leaf is checked anew; no stored data.
// g++ -O3 -std=c++17 -ffp-contract=off -fno-fast-math column_high.cpp -o column_high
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
struct Param{
    I t,H,alpha,eta,G,g,omega,e,a,M,V,drift;
    bool far;
    Param(I t,I h,I z,bool far):t(t),H(h),far(far){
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
        auto x=point(h.l),y=point(h.h);
        G=hull(x[0],y[0]);g=hull(x[1],y[1]);omega=hull(x[2],y[2]);
        auto l=vals(t.l),r=vals(t.h);
        alpha=hull(l[1],r[1]);eta=hull(l[2],r[2]);
        a=G-alpha;
        if(!far){
            e=meet(1/rt(1+4*z*eta/sq(g)),I(0,1));
            M=G+e*a+(1-e)*t/2;
            V=omega+e*(omega-eta)+sq(t/2-a)*e*(1-sq(e));
        }else{
            alpha=eta=I(0,1e-15);
            a=G-alpha;e=I(1-1e-13,1);
            M=2*G+I(-1e-11,1e-11);
            V=2*omega+I(-1e-9,1e-9);
        }
        I d=H/g/(1-eminus(t))*2*e/(1+e);
        drift=hull(0,d/(1+d));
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
Data data(Param& p){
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
    J B=root(D);
    B.a=1;
    I aa=p.e/(1+p.e);
    J S=aa*Q+(1-aa)*B;
    S.a=1;
    // (1-e^2)*exp(i t y)/(1+e)^2 gives minus the product of the two normalized roots.
    check(((1-p.e)/(1+p.e)/S.norm()).h<=.68 && B.norm().l>=(p.t.l>=10?.112:.04));
    J A=(S+p.drift*(J(1,0,0,0,0,0)+I(-1)*S))*inverse(B);
    A.a=1;
    J R=S*T;
    R.a=1;R.b=p.M;
    R.c0=meet(R.c0,-(sq(p.M)+p.V)/2);
    R.c=meet(R.c,R.c0+w*R.g);
    R.X=meet(R.X,1+w*R.c); R.H=meet(R.H,p.M+w*R.d);
    I n=meet(R.norm(),I(0,min((1/(1+I(.64,.65)*w)).h,1.)));
    check(n.l>.08);
    I n2=meet(R.n2(),-p.V+w*R.n4());
    if(w.l>0)n2=meet(n2,(n-1)/w);
    I P=lograte(n,n2);
    P.l=max(P.l,lo(p.t.l>=10?.46:.39));check(P.l<=P.h);
    I n4=R.n4();
    if(w.l>0)n4=meet(n4,(n2+p.V)/w);
    I L=n4/2-sq(n2)*logquot(n)/4;
    if(w.l>0)L=meet(L,(p.V/2-P)/w);
    P=meet(P,p.V/2-w*L);
    J O=R*wave(-p.M);
    check(O.X.l>.15);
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
    I bn=p.t.l>=10?14:8;
    if(w.l>0)X=meet(X,(1-R.X*(1+1/n)/2)/w);
    check((sq(X)+w*sq(Y)).h<=sq(bn).l || (w.l>0 && ((n+1-2*R.X)/(2*w*rt(n))).h<=bn.l));
    X=meet(X,{-bn.h,bn.h});
    if(y.l>0)Y=meet(Y,I(-bn.h,bn.h)/y);
    Data answer={P,F,L,{}};
    J T0=T*wave(-1);
    for(int l=0;l<3;++l){
        if(l){A=A*T0;A.a=1;}
        answer.a[l]={A.c,A.H,A.X*X-w*A.H*Y,A.H*X+A.X*Y,A.c*X+X2-A.H*Y};
    }
    return answer;
}

inline Data merge(Data x,Data y){
    Data z={hull(x.P,y.P),hull(x.F,y.F),hull(x.L,y.L),{}};
    for(int m=0;m<3;++m){
        auto a=x.a[m],b=y.a[m];
        z.a[m]={hull(a.c,b.c),hull(a.h,b.h),hull(a.bx,b.bx),hull(a.bh,b.bh),hull(a.bc,b.bc)};
    }
    return z;
}
static int nv=160,ny=160,nq=3;
static long long tests=0,leaves=0;
static I expneg(I x){
    if(x.l>120)return {0,1e-48};
    x.h=min(x.h,180.);
    if(x.h==180.){
        I q=eminus(x.l);return {0,q.h};
    }
    return eminus(x);
}
static double test(I t,I h,I z,bool far){
    ++tests;
    Param p(t,h,z,far);
    const I loss=t.l>=10?I(.014,.015):I(.054,.055);
    static Data samples[4096];
    I hh=I(69)/(100*ny);
    for(int i=0;i<ny;++i){
        y=hh*I(i,i+1);y.l=max(0.,y.l);w=sq(y);
        samples[i]=data(p);
    }
    // s in [0,1] gives q=s^2/48=1/r. v in [0,19/4].
    I step=I(19)/(4*nv);
    double score=1e6;
    for(int j=nq-1;j>=0;--j){
        I s=I(j,j+1)/nq;
        I q=sq(s)/48; I B=s/rt(48);
        I tot[3]={};
        for(int i=0;i<nv;++i){
            I v=step*I(i,i+1); y=v*B; w=sq(y);
            I slab=y/hh;
            int l=max(0,int(slab.l)),r=int(slab.h);
            check(r<ny);
            auto h=samples[l];
            for(int a=l+1;a<=r;++a)h=merge(h,samples[a]);
            I x=sq(v);
            I u=expneg(x*h.P);
            I psi=.75+x*h.F;
            I ang=y*psi;
            Trig T=trig(ang);
            I co=meet(T.e,1-sq(ang)*T.c);
            for(int m=0;m<3;++m){
                auto A=h.a[m];I d=I(13)/25, B=1+q*d;
                I a=-d*(1+w*A.c)+B*x*A.bx;
                I b=-d*A.h+B*x*A.bh;
                I corr=u*(co*a-y*b*meet(ang*T.s,I(-1,1)));
                double mx=(u*(p.t.l>=10?3:5)*(d+(p.t.l>=10?14:8)*B*x)).h;
                corr=meet(corr,I(-mx,mx));
                tot[m]=tot[m]+corr;
            }
        }
        for(int m=0;m<3;++m)score=min(score,(tot[m]*step-loss).l);
        if(score<=0)break;
    }
    return score;
}
double value(I t,I h,I z,bool far){
    try{return test(t,h,z,far);}catch(Split&){return -2;}
}
static double worst=1e30;
void box(I t,I h,I z,int depth=0){
    bool far=(t.l==48 && t.h==48);
    if(!far)h.h=min(h.h,hi(t.h/24));
    if(h.h<h.l)return;
    double dt=far?0:(t.h-t.l)/max(1.,t.l*.6);
    double dh=h.h-h.l;
    double dz=far?0:(z.h-z.l)*min(1.,hi(15*t.h*t.h*eminus(t.l).h))/(1+z.l);
    bool large=max(dt,max(dh,dz))>.25;
    int k=h.h>1?1:0;
    int base=k?320:112;
    ny=base;nv=k?192:140;nq=3;
    double r=large?-1:value(t,h,z,far);
    if(r<=0 && !large && max(dt,max(dh,dz))<(k?.03:.012)){
        ny=k?640:288;nv=k?300:200;nq=5;
        r=value(t,h,z,far);
    }
    if(r<=0&&depth>28){
        ny=1024;nv=512;nq=10;
        r=value(t,h,z,far);
    }
    if(r>0){++leaves;worst=min(worst,r);return;}
    if(depth>50){
        std::cerr<<"failed "<<t.l<<" "<<t.h<<" H "<<h.l<<" "<<h.h<<" z "<<z.l<<" "<<z.h<<" score "<<r<<std::endl;
        std::exit(1);
    }
    if(dh>=max(dt,dz)){
        double a=(h.l+h.h)/2;
        box(t,{h.l,a},z,depth+1);box(t,{a,h.h},z,depth+1);
    }else if(dt>dz){
        double a=(t.l+t.h)/2;
        box({t.l,a},h,z,depth+1);box({a,t.h},h,z,depth+1);
    }else{
        double a=(z.l+z.h)/2;
        box(t,h,{z.l,a},depth+1);box(t,h,{a,z.h},depth+1);
    }
}
int main(int argc,char**argv){
    static_assert(std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits==53);
    if(std::fegetround()!=FE_TONEAREST)return 2;
    int i=argc>=2?std::atoi(argv[1]):0,j=argc>=3?std::atoi(argv[2]):i;
    if(i<0||j>48||i>j)return 1;
    int l=argc>=4?std::atoi(argv[3]):0,b=argc>=5?std::atoi(argv[4]):16;
    if(l<0||b>16||l>=b)return 1;
    for(int a=i;a<=j;++a){
        I t=(a==48?I(48):I(a?double(a):lo(.4),a+1.));
        I h=I(0,hi(1.56));
        I z=I(157)*I(l,b)/1600;
        z.l=max(0.,z.l);
        box(t,h,z);
        std::cout<<"panel "<<a<<" z "<<l<<" "<<b<<" tests "<<tests<<" leaves "<<leaves<<" lower "<<worst<<std::endl;
    }
}
