#include "two_saddle_disk.hpp"
using namespace disk;
using L=std::array<Box,4>;
int dim;
double rho,A,goal;
long long tries=0,passes=0;
double least=100;
static D ellipse(Box t,D r){
    D z=expD(D(0,t.mid(),t.rad()+1e-14));
    D v(z.a,-z.b,z.r);
    return (r*z+v/r)/2;
}
static double verify(L b,bool small,bool dbg=false){
    ++tries;
    D x=b[0].val(),y=b[1].val(),u=b[2].val(),z(0,b[3].mid(),b[3].rad()+1e-14);
    D w=ellipse(b[dim],D(rho,0,1e-13));
    if(dim==0)x=w;
    else if(dim==1)y=w;
    else if(dim==2)u=w;
    else z=.107*A*D(-w.b,w.a,w.r);
    if(small)z=.045*expD(D(0,b[3].mid(),b[3].rad()+1e-14));
    D t=13.625+2.625*x,H=.15*(1+y),e=.875+.075*u;
    check(H.mag()<=.8&&t.re()>=10&&t.mag()<=18&&z.mag()<=.7&&z.inf()>.01);
    // logarithm of sinh(s/2)/(s/2), first six coefficients
    D B=ell(-z),G=1+H/2;
    constexpr double c[]={0.,1./24,-1./2880,1./181440,-1./9676800,1./479001600,-691./(2730.*12*479001600)};
    D P=1,U=0,W=0;
    for(int n=1;n<=12;n++){
        W=U+W;
        U=1+(1-z)*U;
        P=P*H;
        if(n%2==0){
            D v=D(c[n/2],0,1e-16)*P;
            G=G+n*v;
            B=B-v*W;
        }
    }
    B=B.pad(2e-6);G=G.pad(1e-9);
    D d=expD(-t),al=t*d/(1-d);
    // estimate C_* in log(1-a(E-1)) = -alpha z + z^2 C_*
    double pos=max(0.,-(-t*z).re());
    check(pos<2);
    double v=expD(pos).mag(),a=al.mag()*v;
    check(a*z.mag()<.02);
    D C(0,0,a*(t.mag()/2+a)+1e-9);
    D b0=t/2-G+al;
    D Z=z*(b0-z*(B+C));
    D Y=expD(2*Z),Delta=1+(1-e*e)*(Y-1);
    check(Delta.re()>.011);
    D R=cr(Delta);
    // path in Z and e, retain cancellations for small Z
    D Q=1+R;
    D Fz=e-e/R,Fe=Z+(1-Y)/(R*Q);
    D Z0=Z.point(),ee=e.point();
    D Y0=expD(2*Z0),R0=cr(1+(1-sq(ee))*(Y0-1));
    D ratio=(ee+R0)/(1+ee);
    D F0=logD(ratio)-(1-ee)*Z0;
    D F=F0.pad(Fz.mag()*Z.r+Fe.mag()*e.r+1e-10);
    D phi=(1+e)*B+e*C+F/sq(z);
    if(dbg)std::cerr<<"t="<<t.a<<" H="<<H.a<<" e="<<e.a<<" z="<<z.a<<" "<<z.b<<" phi "<<phi.a<<" "<<phi.b<<" rad "<<phi.r<<" Delta="<<Delta.re()<<"\n";
    if(phi.re()<=goal)return phi.re();
    // norm bounds on amplitudes and kernel coefficients
    D T=expD(z*(G+z*B)),C0=expD(z*(-al+z*C));
    D R1=(e+R)/(1+e);
    D Q0=T*C0;
    D R2=T*Q0*R1;
    D J=(R2-1)/z;
    if(dbg)std::cerr<<"J "<<J.mag()<<" R2 "<<R2.mag()<<"\n";
    double cm=J.mag()*J.mag()/(2*R2.inf()), sm=J.mag()*(1+R2.mag())/(2*R2.inf());
    check(cm>0&&sm>0&&cm<119&&sm<49);
    D delta=2*e/(1+e)*(expD(H)-1)/(1-d);
    D norm0=inv(1+delta);
    double v1=max(1.,T.mag()*T.mag());
    double v2=max(R1.mag(),norm0.mag()*(R1.mag()+delta.mag()*inv(Q0).mag()));
    if(dbg)std::cerr<<"A "<<v1*v2/R.inf()<<"\n";
    check(R.inf()>0&&v1*v2/R.inf()<79);
    return phi.re();
}
void cover(L b,bool small,int d=0){
    if(d>78){
        std::cerr<<"fail "<<tries;
        for(auto v:b)std::cerr<<" ["<<v.l<<","<<v.h<<"]";
        std::cerr<<"\n";try{verify(b,small,true);}catch(Split&){}
        exit(2);
    }
    double h=0;int j=-1;
    for(int i=0;i<4;i++){
        double a=b[i].rad();
        if(i==dim)a*=i==3?12.:i==1?1.2:1.;
        else a*=i==0?1.:i==1?.11:i==2?.8:small?6.:14.;
        if(a>h)h=a,j=i;
    }
    if(h<.4){
        try{
            double v=verify(b,small);
            if(v>goal){least=min(least,v);++passes;return;}
        }catch(Split&){}
    }
    double m=b[j].mid(),w=b[j].h;
    b[j].h=m;cover(b,small,d+1);
    b[j].l=m;b[j].h=w;cover(b,small,d+1);
}
void domain(int i,double radius,double band,double low){
    dim=i;rho=radius;A=band;goal=low+1e-12;
    L b={Box{-1,1},Box{-1,1},Box{-1,1},Box{.045,.107*A+1e-13}};
    b[dim]={-3.142,3.142};
    tries=passes=0;least=100;
    cover(b,false);
    if(dim!=3){
        b[3]={-3.142,3.142};
        cover(b,true);
    }
    std::cout<<std::setprecision(9)<<"PASS "<<dim<<" rho "<<rho<<" A "<<A<<" goal "<<low<<" leaves "<<passes<<" tries "<<tries<<" min "<<least<<"\n";
}
int main(){
    static_assert(std::numeric_limits<double>::is_iec559&&std::numeric_limits<double>::digits==53);
    if(std::fegetround()!=FE_TONEAREST)return 2;
    domain(0,1.62,5.75,.25);
    domain(1,6,5.75,.25);
    domain(2,2.05,5.75,-.35);
    domain(3,1.06,5.75,.25);
    for(int i=0;i<3;++i)domain(i,1.17,1.7,1.08);
}
