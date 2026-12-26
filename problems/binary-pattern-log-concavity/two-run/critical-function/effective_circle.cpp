// Complex interval contours for the uniform analytic expansion of the lattice rows.
#define FRONTIER_EMBED
#include "envelope_high.cpp"
#undef FRONTIER_EMBED
#include <iomanip>
namespace circ {
struct C{
    I a,b;
    C(double x=0):a(x),b(0){}
    C(I x,I y=0):a(x),b(y){}
};
C operator+(C z,C w){return {z.a+w.a,z.b+w.b};}
C operator-(C z,C w){return {z.a-w.a,z.b-w.b};}
C operator-(C z){return {-z.a,-z.b};}
C operator*(C z,C w){return {z.a*w.a-z.b*w.b,z.a*w.b+z.b*w.a};}
I size(C z){return sq(z.a)+sq(z.b);}
C operator/(C z,C w){
    I h=size(w);C v=z*C(w.a,-w.b);
    return {v.a/h,v.b/h};
}
C scale(C z,I q){return {q*z.a,q*z.b};}
C unit(I a){
    Trig h=trig(a);
    return C(h.e,meet(a*h.s,I(-1,1)));
}
C exneg(C z){return scale(unit(-z.b),eminus(z.a));}
C rootc(C z){
    check(z.a.l>0);I r=rt((rt(size(z))+z.a)/2);
    return {r,z.b/(2*r)};
}
I series(I q,bool neg){
    I t=neg?-sq(q):sq(q);
    int M=neg?56:20;
    check(mag(q)<(neg?.69:.334));
    I r;
    for(int j=M;j>=0;--j)r=1/I(2*j+1)+t*r;
    return 2*q*r+I(-1e-17,1e-17);
}
I logreal(I x){
    check(x.l>0);
    int h=0;
    while(x.l>1.8){x=x/2;++h;}
    while(x.h<.6){x=x*2;--h;}
    return series((x-1)/(x+1),false)+h*I(.693147180559944,.693147180559946);
}
I lg(I x){return hull(logreal(x.l),logreal(x.h));}
I arg(C z){
    check(z.a.l>0);
    I t=z.b/(z.a+rt(size(z)));
    return hull(series(t.l,true),series(t.h,true));
}
C logc(C z){return {lg(size(z))/2,arg(z)};}
constexpr double rr=17./64.;
constexpr double dt=1./2048.,dl=1./128.;
constexpr double dv=1./524288.;
C fexp(C x){
    check(size(x).h<1e-8);
    return 1+x*(.5+scale(x,I(1)/6))+C(I(-1e-12,1e-12),I(-1e-12,1e-12));
}
long long count[2],calls[2];
void test(I t,I l,I a,int mode){
    ++calls[mode];
    C T(t+I(-dt,dt),I(-dt,dt)),L(l+I(-dl,dl),I(-dl,dl));
    C s=mode?C(0,a):scale(unit(a),rr);
    C b=1+s,V=exneg(T),Q=exneg(T*b);
    C U=1-V,H=1-Q;
    C v(I(-dv,hi(1./381288)+dv),I(-dv,dv));
    C x=T*v,xb=x*b;
    C f=fexp(x),fb=fexp(xb);
    C j=4*L*(T*T),D0=1+j*V*(f*f)/(U*U),D=1+j*(b*b)*Q*(fb*fb)/(H*H);
    check(D0.a.l>1&&D.a.l>.1);
    C z0=rootc(D0),z=rootc(D),e=1/z0;
    C rho=(1-z)/(1+z);
    check(size(rho).h<.25);
    C g=x+1/f;
    C m=g+e*(g-T*V/U)+(1-e)*scale(T,.5);
    check(m.a.l>2&&m.a.h<4&&mag(m.b)<.003);
    C EL=f/fb;
    C r=(EL*EL)*H/U*((1+z)/(1+z0))/(b*b);
    check(r.a.l>.1);
    C d0=2*x*f/(U*(1+z0)),db=2*xb*fb/(H*(1+z));
    check(size(db).h<1e-5 && size(d0).h<1e-5);
    C amp=(1+1/z)/(1+e);
    I ar=rt(size(r)),az=rt(size(amp)),ib=rt(size(EL))/rt(size(b));
    I fa=az*hull(1,hull(ib,sq(ib)))*hull(1,hull(1/ar,hull(ar,sq(ar))));
    check((fa*1.01).h<16);
    if(!mode){
        // s^(-2)=conj(s)^2 / |s|^4
        C h=logc(r)+m*s;
        I x=(h.a*(sq(s.a)-sq(s.b))+2*h.b*s.a*s.b)/I(rr*rr*rr*rr);
        check(x.l>1.601);
    }else{
        check(ar.h<.893);
    }
}
void panel(I t,I l,I a,int mode,int depth=0){
    try{test(t,l,a,mode);++count[mode];return;}catch(Split&){}
    if(depth>40){
        std::cerr<<std::setprecision(17)<<"inconclusive "<<mode<<" "<<t.l<<" "<<t.h<<" "<<l.l<<" "<<l.h<<" "<<a.l<<" "<<a.h<<std::endl;
        exit(1);
    }
    double x=t.h-t.l,z=(l.h-l.l)/65,h=(a.h-a.l)*(mode?13:3);
    if(h>=x&&h>=z){
        double m=(a.l+a.h)/2;
        panel(t,l,{a.l,m},mode,depth+1);panel(t,l,{m,a.h},mode,depth+1);
    }else if(x>=z){
        double m=(t.l+t.h)/2;
        panel({t.l,m},l,a,mode,depth+1);panel({m,t.h},l,a,mode,depth+1);
    }else{
        double m=(l.l+l.h)/2;
        panel(t,{l.l,m},a,mode,depth+1);panel(t,{m,l.h},a,mode,depth+1);
    }
}
void run(int start,int end){
    check(start>=0&&start<end&&end<=32);
    for(int mode=0;mode<=1;++mode){
        for(int g=start;g<end;g++){
            double m=mode?.25:0,step=mode?1./128.:13./128.;
            panel({lo(11.45),hi(12.55)},{70.125,73},{m+step*g,m+step*(g+1)},mode);
        }
        std::cout<<"PASS "<<mode<<" "<<start<<" "<<end<<" boxes "<<count[mode]<<" calls "<<calls[mode]<<std::endl;
    }
}
}
#ifndef SINGLE_SADDLE
int main(int argc,char**argv){
    static_assert(std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits==53);
    if(std::fegetround()!=FE_TONEAREST||argc!=3)return 2;
    circ::run(std::atoi(argv[1]),std::atoi(argv[2]));
}

#endif
