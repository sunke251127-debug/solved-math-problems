// C++17. Run with IEEE binary64, round-to-nearest, no fast math, no contraction.
// Interval certificate for r >= 240 in the finite lattice problem, p>=2623 and tilt 0.4..200.
// Every range used in a successful leaf is checked anew; no stored data.
// g++ -O3 -std=c++17 -ffp-contract=off -fno-fast-math medium_high.cpp -o medium_high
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
    I n=rt(z.norm()),x=rt((n+z.X)/2);
    I a=rt(z.a),b=z.b/(2*a),c=(z.n2()/(n+z.a)+z.c)/(2*(x+a));
    I d=(z.d-2*b*c)/(2*x),h=z.H/(2*x);
    return {a,b,c,d,(z.c0+sq(b))/(2*a),(z.g-sq(c)+(h+b)*d)/(2*a),x,h};
}
inline I cos4(I x){return meet(I(1)/24-sq(x)*I(0,1)/720,I(0,hi(1./24)));}
inline J wave(I t){
    Trig m=trig(t*y);
    return {1,t,-sq(t)*m.c,t*sq(t)*m.d,-sq(t)/2,sq(sq(t))*cos4(t*y),m.e,t*m.s};
}
static I scaleRange(0,1);
struct Param{
    I t,z; bool far;
    I a,b,W,e,f,M,V,alpha,eta,H,G,omega,drift;
    I step,g,cap;
    Param(I t,I z,bool far=false,I vv=scaleRange):t(t),z(z),far(far){
        I p=eminus(t.l),q=eminus(t.h);
        alpha=hull(t.l*p/(1-p),t.h*q/(1-q));
        eta=hull(sq(I(t.l))*p/sq(1-p),sq(I(t.h))*q/sq(1-q));
        alpha=meet(alpha,I(0,1));eta=meet(eta,I(0,1));
        // H=t/p, G=H/(1-exp(-H)), omega=G(G-H)
        step=vv/2623;H=t*step;
        cap=I(70136221)/1000000+5477*step+301000*sq(step);
        G=1+H/2+sq(H)*I(0,hi(1./12));
        g=1-H/2+sq(H)*I(0,hi(1./12));
        omega=1-sq(H)*I(0,hi(1./12));
        a=G-alpha;b=t/2-a;W=omega-eta;
        e=meet(1/rt(1+4*z*cap/(I(70136221)/1000000)*eta/sq(g)),I(0,1));
        f=e*(1-sq(e));
        M=G+e*a+(1-e)*t/2;
        V=omega+e*W+sq(b)*f;
        // drift is epsilon/(1+epsilon/xi)/xi, xi the positive unscaled root
        I b0=H/g/(1-eminus(t))*2*e/(1+e);
        drift=hull(0,b0/(1+b0));
    }
    I Fe(){return -2*M*b-W-sq(b)*(1-3*sq(e));}
    I Ft(){
        I od=omega*(2+H-2*G)/t;
        I wd=od+2*(t/2-1+alpha)*eta/t;
        return 2*M*(M-V)/t-od-f*b/t*W-e*wd-2*b*(.5-(a-W)/t)*f-sq(b)*f*b/t*(1-3*sq(e));
    }
    I F(){return sq(M)-V;}
    I Fv(){
        I gd=.5+H*I(0,hi(1./6));
        I om=-H*I(0,hi(1./6));
        I ed=-f*((5477+602000*step)/cap-2*t*(gd-1)/g)/2;
        return (2*M*(1+e)+2*b*f)*t*gd-(1+e)*t*om+Fe()*ed;
    }
    I bound(){
        if(far)return F();
        double mid=(t.l+t.h)*.5;
        I s=Fe();
        I zz=s.l>=0?I(z.h):s.h<=0?I(z.l):z;
        Param h(t,zz),k(mid,zz);
        I v=k.F();
        if(zz.l!=zz.h){
            double m=(zz.l+zz.h)*.5;
            Param b(mid,m);
            v=meet(v,b.F()+(k.e-b.e)*k.Fe());
        }
        if(zz.l==zz.h){
            I d=k.Fv();
            double pp=d.l>=0?scaleRange.l:d.h<=0?scaleRange.h:(scaleRange.l+scaleRange.h)*.5;
            Param b(mid,zz,false,pp);
            I lb=b.F()+(k.step-b.step)*d;
            v=meet(v,lb);
        }
        I ans=v+(t-mid)*h.Ft();
        check(ans.l<=F().h);
        return {max(ans.l,F().l),F().h};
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
    // (e^(H(1-iy))-1)/(e^H-1)
    I G=p.G, H=p.H; Trig d=trig(H*y);
    J T=inverse(J(1,-G,-G*H*d.c,-G*sq(H)*d.d,-G*H/2,G*sq(H)*H*cos4(H*y),
                  1-w*G*H*d.c,-G*d.s));
    T.a=1;T.b=G;
    J Q=U*T;
    Q.a=1;Q.b=p.a;
    // Characteristic function of a variable on [0,t].
    Q.c=meet(Q.c,{-hi(sq(t).h/2),0});
    Q.d=meet(Q.d,{-hi((sq(t)*t).h/6),0});
    Q.g=meet(Q.g,{0,hi(sq(sq(t)).h/24)});
    J D=sq(p.e)*(Q*Q)+E;
    D.a=1;
    J B=root(D);
    B.a=1;
    I aa=p.e/(1+p.e);
    J S=aa*Q+(1-aa)*B;
    S.a=1;
    // (1-e^2)*exp(i t y)/(1+e)^2 gives minus the product of the two normalized roots.
    check(((1-p.e)/(1+p.e)/S.norm()).h<=.915);
    J A=((1-p.drift)*S+J(p.drift,0,0,0,0,0))*inverse(B);
    A.a=1;
    J R=S*T;
    R.a=1;R.b=p.M;
    R.c0=meet(R.c0,-(sq(p.M)+p.V)/2);
    R.c=meet(R.c,R.c0+w*R.g);
    R.X=meet(R.X,1+w*R.c); R.H=meet(R.H,p.M+w*R.d);
    I n=meet(R.norm(),I(0,min((1/(1+I(.997,.998)*w)).h,1.)));
    check(n.l>.12);
    I n2=meet(R.n2(),-p.V+w*R.n4());
    if(w.l>0)n2=meet(n2,(n-1)/w);
    I P=lograte(n,n2);
    P.l=max(P.l,lo(p.t.l>=10?.76:.47));check(P.l<=P.h);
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
    X2=X2/R.X;
    if(w.l>0)X2=meet(X2,(X-s0)/w);
    check((sq(X)+w*sq(Y)).h<=225 && A.norm().h<=9);
    Data answer={P,F,L,{}};
    J T0=T*wave(-1);
    for(int l=0;l<3;++l){
        if(l){A=A*T0;A.a=1;}
        answer.a[l]={A.c,A.H,A.X*X-w*A.H*Y,A.H*X+A.X*Y,A.c*X+X2-A.H*Y};
    }
    return answer;
}

#include "medium_series.hpp"
inline Data merge(Data x,Data y){
    Data z={hull(x.P,y.P),hull(x.F,y.F),hull(x.L,y.L),{}};
    for(int m=0;m<3;++m){
        auto a=x.a[m],b=y.a[m];
        z.a[m]={hull(a.c,b.c),hull(a.h,b.h),hull(a.bx,b.bx),hull(a.bh,b.bh),hull(a.bc,b.bc)};
    }
    return z;
}
static int nv=120,ny=160,nq=2;
static long long tests=0,leaves=0;
static I expneg(I x){
    if(x.l>120)return {0,1e-48};
    x.h=min(x.h,180.);
    if(x.h==180.){
        I q=eminus(x.l);return {0,q.h};
    }
    return eminus(x);
}
static double test(I t,I z,bool far){
    ++tests;
    Param p(t,z,far); I a0=p.bound();
    if(a0.l<=0)return -1;
    I lead=I(1.2533,1.2534)*a0/(2*p.V*rt(p.V));
    // total allowance for the second root, outer arc, and the Gaussian tails
    const I loss=t.l>=10?I(.000059,.00006):I(.024,.025);
    if(lead.l<loss.h)return -1;
    if(!far){
        double zeta=lead.l-loss.h;
        int n=0;
        if(zeta>.10)n=1;
        else if(zeta>.025)n=2;
        else if(zeta>.008)n=3;
        else if(zeta>.004)n=4;
        else if(zeta>.002)n=5;
        else if(zeta>.0015)n=6;
        else if(zeta>.0012)n=7;
        else n=8;
        int cap[9]={0,48,72,125,220,310,480,640,1050};
        int levels[9]={0,1,2,3,4,8,14,20,30};
        // Refine the quadrature only after the outer parameter box is small.
        double span=max(t.h-t.l,(z.h-z.l)/max(z.h,5.));
        if(n>=4 && span>zeta*7.)return -1;
        ny=cap[n]; nv=ny*3/2; nq=levels[n];
        if(t.l<10){ny=max(ny,t.h<=4?88:156); nv=ny; nq=max(nq,t.h<=4?2:3);}
    }
    SmallArc arc(p);
    static Data samples[4096];
    I hh=I(3)/(10*ny);
    for(int i=0;i<ny;++i){
        y=hh*I(i,i+1);y.l=max(0.,y.l);w=sq(y);
        samples[i]=arc.refine(data(p));
    }
    // Interval in q=1/r, using s=sqrt(240 q).
    double score=(lead-loss).l;
    const int full=nv;
    auto level=[&](int j1,int j2){
        I s=I(j1,j2)/nq;
        I q=sq(s)/240; I B=s/rt(240);
        I tot[3]={};
        int count=full;
        // Coarser away from the largest q.
        if(p.t.l>=10 && ny>=400){
            if(2*j2<=nq) count=full/5;
            else if(4*j2<=3*nq) count=full/3;
            else if(8*j2<=7*nq) count=full/2;
        }
        for(int i=0;i<count;++i){
            I v,step;
            if(p.t.l>=11 && p.t.h<=13 && p.V.l>=4 && ny>=400){
                // [0,2], [2, 2.5], [2.5,4.6]
                int a=count*3/4,b=count*7/8;
                if(i<a){step=I(2)/a;v=step*I(i,i+1);}
                else if(i<b){step=I(.5)/(b-a);v=2+step*I(i-a,i-a+1);}
                else {step=I(21)/(10*(count-b));v=2.5+step*I(i-b,i-b+1);}
            } else{step=I(23)/(5*count);v=step*I(i,i+1);}
            y=v*B; w=sq(y);
            I slab=y/hh;
            int l=max(0,int(slab.l)),r=int(slab.h);
            check(r<ny);
            auto h=samples[l];
            for(int a=l+1;a<=r;++a)h=merge(h,samples[a]);
            I x=sq(v);
            I P0=x*sq(p.M)/2-.5;
            I g=expneg(p.V*x/2);
            I u=expneg(x*h.P);
            I psi=1.75+x*h.F;
            I ang=y*psi;
            Trig T=trig(ang);
            I co=meet(T.e,1-sq(ang)*T.c);
            I Lpart=hull(u,g)*sq(x)*h.L*P0;
            for(int m=0;m<3;++m){
                auto A=h.a[m];
                I e=m==0?I(119)/1000:I(609)/1000;
                I d=.5-q*e;
                I D=x*(-.5*A.c+x*A.bc+d*A.bx)+e*(1+w*A.c);
                I P1=-d*A.h+(1+q*d)*x*A.bh;
                I corr=u*(co*D-x*(sq(psi)*T.c*P0+psi*T.s*P1))+Lpart;
                tot[m]=tot[m]+corr*step;
            }
        }
        double z=(lead-loss).l;
        for(int m=0;m<3;++m)z=min(z,(lead-loss+tot[m]*q).l);
        return z;
    };
    auto go=[&](auto&& self,int j1,int j2)->double{
        auto z=level(j1,j2);
        if(z>0||j2<=j1+1)return z;
        int mid=(j1+j2)/2;
        auto a=self(self,mid,j2);
        if(a<=0)return a;
        return min(a,self(self,j1,mid));
    };
    if(nq<4){
        for(int i=nq-1;i>=0;--i){
            score=min(score,level(i,i+1));if(score<=0)return score;
        }
    }else{
        score=level(nq-1,nq); if(score<=0)return score;
        int left=nq-1;
        for(int d=2;left>0;d*=2){
            int at=max(0,left-d);
            score=min(score,go(go,at,left));if(score<=0)return score;
            left=at;
        }
    }
    return score;
}
static double value(I t,I z,bool far=false){
    try{return test(t,z,far);}catch(Split&){return -2;}
}
void box(I t,I z,int depth=0){
    double b=value(t,z);
    if(b>0){++leaves;return;}
    if(depth>55){
        std::cerr<<"failed "<<t.l<<" "<<t.h<<" "<<z.l<<" "<<z.h<<" v "<<scaleRange.l<<" "<<scaleRange.h<<" score "<<b<<std::endl;std::exit(1);
    }
    double dt=(t.h-t.l)*max(2.,z.h*.7);
    double dz=z.h-z.l;
    if((scaleRange.h-scaleRange.l)*(t.l>=10&&t.h<=14?1.1:.017)>max(dt,dz)){
        auto vv=scaleRange;double a=(vv.l+vv.h)*.5;
        scaleRange={vv.l,a};box(t,z,depth+1);
        scaleRange={a,vv.h};box(t,z,depth+1);
        scaleRange=vv;
    }else if(dt>dz){
        double a=(t.l+t.h)/2;
        box({t.l,a},z,depth+1);box({a,t.h},z,depth+1);
    }else{
        double a=(z.l+z.h)/2;
        box(t,{z.l,a},depth+1);box(t,{a,z.h},depth+1);
    }
}
int main(int argc,char**argv){
    static_assert(std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits==53,"IEEE binary64");
    if(std::fegetround()!=FE_TONEAREST)return 2;
    if(argc>=4){ny=std::atoi(argv[1]);nv=std::atoi(argv[2]);nq=std::atoi(argv[3]);}
    if(ny<10||ny>4096||nv<10||nv>10000||nq<1||nq>100)return 2;
    if(argc==5){
        double step=std::atof(argv[4]);
        for(double a:{0.4,1.,3.,4.,5.,6.,6.37,7.,7.5,8.,8.5,9.,9.5,9.99,11.97,12.,12.05,12.11,12.25}){
            std::cout<<a;
            for(double b:{0.,1.,4.,10.,30.,50.,70.136221})
                std::cout<<" "<<value({a,a+step},{max(0.,b-step*max(5.,b)),b});
            std::cout<<std::endl;
        }
        std::cout<<"far "<<value({48,200},{0,70.136221},true)<<std::endl;
        return 0;
    }
    int start=0,end=47;
    if(argc==6){start=std::atoi(argv[4]);end=std::atoi(argv[5]);}
    if(start<0||start>end||end>47)return 2;
    I Z={0,hi(70.136221)};
    if(argc==8){start=std::atoi(argv[4]);end=std::atoi(argv[5]);}
    if(start<0||start>end||end>47)return 2;
    for(int i=start;i<=end;++i){
        int a=argc==8?std::atoi(argv[6]):0,b=argc==8?std::atoi(argv[7]):64;
        if(a<0||b>64||a>=b||(!i&&(a||b!=64)))return 2;
        box({i?double(i)+a/64.:lo(.4),double(i)+b/64.},Z);
        std::cout<<"panel "<<i<<" ["<<a<<","<<b<<"] cumulative "<<tests<<" leaves "<<leaves<<std::endl;
    }
    ny=72;nv=108;nq=2;
    double f=value({48,200},Z,true);if(!(f>0)){std::cerr<<"48..200 unresolved "<<f<<std::endl;return 1;}
    std::cout<<"checked "<<start<<".."<<end<<" far "<<f<<std::endl;
}
