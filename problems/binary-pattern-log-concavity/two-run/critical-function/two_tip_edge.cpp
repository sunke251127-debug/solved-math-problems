#define TWO_STRUCTURE_HELPERS_ONLY
#include "two_structure_integral.cpp"
#undef TWO_STRUCTURE_HELPERS_ONLY
// 15-edge.md, standard saddle at n-(r+s-2k), with the two roots kept separate.
namespace edge {
using namespace continuous_test;
constexpr int kmin=352;
constexpr double ZMAX=1187500;
// x is the saddle radius and h = 1/sqrt(k*x).
struct Param{
 int p; bool rot=false; I mid2=0,mid3=0;
 I x,y,h,e,m,W,h0,maxK,b,d,S,base,del,Inv,om,v0;
 bool need=true;
 Param(int p_,I xx,I hh,I dd,bool rotation=false):p(p_),rot(rotation),x(xx),y(1-x),h(hh),d(dd) {
    // d=(1-e^2)/x
    I t=1,a=0,g=0;
    S=1;
    I x1=1,off=I(p-2)/2;
    mid2=sq(off);mid3=-mid2*off;
    for(int j=1;j<p;j++){
        S=S+x1*x;mid2=mid2+sq(j-off)*x1*x;mid3=mid3+sq(j-off)*(j-off)*x1*x;
        a=a+j*x1;
        g=g+j*j*x1;
        if(j==p-3)t=x1*x;
        x1=x1*x;
    }
    a=a/S;g=g/S;mid2=mid2/S;mid3=mid3/S;
    I input=d;
    if(rot)d=(1-sq(input))/x;
    I z=sq(S)*d;
    I e2=1-x*d;
    e2.l=max(e2.l, (I(1)/(1+4*ZMAX*x*t/sq(S))).l);
    e2.h=min(e2.h,1.);
    if(rot){I input2=sq(input);e2.l=max(e2.l,input2.l);e2.h=min(e2.h,input2.h);}
    else e2.l=max(e2.l,.5625);
    if(e2.h<e2.l || (z-4*ZMAX*t*e2).l>0) {need=false;return;}
    e=rt(e2);
    I x0=1;
    for(int j=0;j<p-4;j++) x0=x0*x;
    if((z*sq(h)-I(4.061)*x0*e2).l>0 || (x*sq(h)).l>(I(1)/kmin).h){need=false;return;}
    if(x0.l>0) e2.l=max(e2.l,(z*sq(h)/(4.061*x0)).l);
    if(e2.l>e2.h){need=false;return;}
    e=rt(e2);
    if(rot)d=meet(d,(1-e2)/x);
    if(x.l>0)h.h=min(h.h,rt(I(1)/(kmin*I(x.l))).h);
    if(z.l>0){
      I R=4.061*x0*e2/z;
      if(R.h<1e-22){need=false;return;}
      h.h=min(h.h,rt(I(R.h)).h);
    }
    if(h.h<h.l){need=false;return;}
    I r0=(g-x*sq(a)); r0.l=max(0.,r0.l);v0=r0;
    b=I(p-2)/2-x*a;
    b=meet(b,I(-.5,(p-2)*.5));
    W=1+sq(y)*e*(r0+d*sq(b));
    W.l=max(1.,W.l);
    if(rot)W=meet(W,1+sq(y)*e*(mid2-sq(e*b))/x);
    m=2*y+x+y*(I(p-2)/2*(x*d/(1+e))+e*x*a);
    m=meet(m,1+y*(I(p)/2-b*e));
    Inv=x*W/sq(m);
    h0=h/rt(W);
    del=2*e/(2*e+x*S*(1+e)); // 1/(1+lambda)
    maxK=W/sq(m*h);
    base=1/(1+e);
    om=e2;
 }
};
long long nodes_checked=0;
inline I monoexp(I v){return aminus(v);}
inline C ex1(Trig &g,I t){return {g.s,t*g.c};}
inline C ex2(Trig &g,I t){return {g.c,-t*g.d};}
inline C exa(Trig &g,I t){return {g.e,meet(g.s*t,I(-1,1))};}
inline C disk1(C a,double u){return inter(a,disk(I(u)));}
inline I upperrow(I g,I h2) {
    // (1+g/k)^(-k/2), h2>=1/k
    return monoexp(g/(2*(1+g*h2)));
}
double node(Param&p,I q,int &mode){
    ++nodes_checked;
    int n=p.p;
    I w=q*p.h0,th=p.y*w;
    if(th.l>3.14160){mode=2;return 0.;}
    I yy=sq(p.y),q2=sq(q),x=p.x,h=p.h,d=p.d,e=p.e;
    I tt(0,min(th.h,3.14160));
    I sinc=trig(I(tt.h)/2).s;
    I c=sq(sinc);
    I dens=upperrow(c*q2/p.W,I(min((x*sq(h)).h,.00285)));
    I support=meet(th,I(0,hi(3.14160)));
    I zbound=extend_lo(p.b*trig(p.b*support).s-x*p.v0*support/2,0);
    I swing=sq(p.y)*e*(c/sq(p.S)+p.d*sq(zbound))/2;
    // This covers the whole row even when the two roots coincide.
    double crd=(I(12)*p.maxK*dens*monoexp(swing*q2/p.W*(1-I(2)/kmin))).h;
    if(crd<1e-8){mode=0;return -crd;}
    mode=1;
    if(th.h>3.14159)return -crd;
    try{
        C z(0,th),z0(0,w);
        Trig trig1=trig(th);
        C E=exa(trig1,th),e1=ex1(trig1,th),e2=ex2(trig1,th);
        C ee=square(E),e21=e1*(1+E);
        C U=inv(1-x*z0*e1);
        C Rn,R1,Z,G,amp,pref;
        if(p.rot){
            // Center the geometric sum at (p-2)/2. Its second remainder
            // is bounded by the exact first four moments and their support.
            I b=I(n-2)/2,a=1+I(n)/2;
            I v=p.mid2, w2=sq(th), bound=sq(b+1)*v;
            C Z2(v/2-I(0,1)*bound*w2/24,p.mid3*th/6+sym((bound*(b+1)*w2*th/120).h));
            Z2=inter(Z2,C(I(0,(v/2).h),sym((v*(b+1)*th/6).h)));
            C Z1=-p.b+z*Z2,Q=1+z*Z1;
            Q=disk1(Q,1);
            C D=cr(1+p.om*z*Z1*(1+Q));
            check(norm(D).l>.01);
            C D1=p.om*Z1*(1+Q)/(1+D);
            C D2=p.om*(2*Z2+square(Z1)+p.b*D1)/(1+D);
            C B1=(e*Z1+D1)*p.base,B2=(e*Z2+D2)*p.base;
            C B=1+z*B1;
            I ng=meet(norm(B),1+w2*(norm(B1)-2*B2.x));
            I rho=((1-e)/(1+e))/rt(ng);
            check(rho.h<.92 || 1<=(rt(ng)*(1+e)).l);
            Trig t0=trig(a*th);
            C E0=exa(t0,a*th),E2=ex2(t0,a*th);
            Rn=E0*U*B;
            R1=U*(p.m+z*(p.y*(sq(a)*E2*B+a*B1+B2)+x*e2));
            Z=p.y*e2+x*square(e1)*ell(-x*z0*e1)
                +yy/x*(B2-square(B1)*ell(z*B1));
            G=phase(b*th)*B;
            amp=U*B/D;
        }else{
            // At e >= 3/4 keep the powers of x in the divided differences.
            C b1=e1,b2=e2,expo=E,q1=b1,qb=b2;
            I xj=1;
            C au,au1,au2;
            for(int j=2;j<n;j++){
                b2=b2+b1+expo*e2;
                b1=b1+expo*e1;expo=expo*E;
                if(j==n-2){au=expo;au1=b1;au2=b2;}
                xj=xj*x;
                q1=q1+xj*b1;
                qb=qb+xj*b2;
            }
            q1=q1/p.S;qb=qb/p.S;
            C Q=1+x*z*q1;
            C F=square(Q),D0=au/F;
            C F1=(au1-x*q1*(1+Q))/F, F2=(au2-2*x*qb-square(x*q1)-2*p.b*x*q1*(1+Q))/F;
            C D=cr(1+x*d*inter(D0-1,z*F1));
            C D1=x*d*F1/(1+D);
            C B=(e+D)*p.base;
            C B1=d*p.base*F1/(1+D);
            C B2=d*p.base*(F2-p.b*D1)/(1+D);
            D=inter(D,1+z*D1);
            B=inter(B,1+x*z*B1);
            C G1=q1+Q*B1, G2=qb+B2+x*q1*B1;
            G=inter(Q*B,1+x*z*G1);
            Rn=ee*U*G;
            R1=U*(p.y*(e21*G+x*G1)+x*e1);
            R1=inter(R1,U*(p.m+z*(p.y*((2*e2+square(e1))*G+x*(2*G1+G2))+x*e2)));
            I ng=meet(norm(G),1+sq(th)*x*(x*norm(G1)-2*G2.x));
            I rho=((1-e)/(1+e))/rt(ng);
            check(norm(Q*D).l>.01);
            check(rho.h<.92 || 1<=(rt(ng)*(1+e)).l);
            Z=p.y*e2+x*square(e1)*ell(-x*z0*e1)
                + yy*(qb-x*square(q1)*ell(x*z*q1)+B2-x*square(B1)*ell(x*z*B1));
            amp=U*B/D;
        }
        pref=1+(1-p.del)*(E*G-1);
        C expo2=q2/p.W*Z;
        // Global characteristic function attenuation for both roots.
        I w4=sq(th);
        I c0=p.v0*(1-sq(I(n-1))*w4/12);
        c0=extend_lo(c0,(c/sq(p.S)).l);
        I zeta=-p.b-w4*p.mid3/6+sym((sq(w4)*p.mid2*I(n*n*n)/960).h);
        I extra=yy*e*(c0+d*sq(zeta))/2;
        I screen=extra*q2/p.W;
        I bound=screen+c*q2/p.W/(2*(1+c*q2/p.W*I(min((x*sq(h)).h,.00285))));
        expo2.x=meet(expo2.x,I(bound.l,expo2.x.h));
        if(expo2.x.l>40.){mode=0;return -min(crd,(20*(p.Inv+q2*norm(R1/p.m)/rt(norm(Rn)))*I(5e-18)).h);}
        // The unmarked III amplitude is the base for the other three.
        C T=q2*square(R1/p.m)/Rn-p.Inv;
        C main=monoexp(expo2.x)*phase(-expo2.y)*T;
        C D1a=main*amp;
        I merit=D1a.x;
        merit=hull(merit,(D1a*U).x);
        merit=hull(merit,(D1a*pref).x);
        merit=hull(merit,(D1a*pref/G).x);
        mode=0;
        return max(merit.l,-crd);
    }catch(Split&){return -crd;}
}
double integrate(Param&p,double step){
    I total=0;double q=0,maxstep=32*rt(p.W).h;
    while(q<maxstep){
        double ds=q<4?step:q<8?step*2:q<16?step*4:step*8;
        int mode; double score=node(p,I(q,q+ds),mode);
        total=total+I(score)*ds;q+=ds;
        if(total.l< -5.0)break;
        if(mode==2)break;
    }
    return total.l;
}
}
namespace edge {
long long leaf=0,pruned=0,attempt=0;
int maxdep=0;
double minsc=100;
bool rotation=false;
bool cover(int p,I x,I h,I d,int dep=0){
    try{
    Param P(p,x,h,d,rotation);
    if(!P.need){++pruned;return true;}
    h=P.h;
    double sx=(x.h-x.l)/std::max(.04,std::min(x.h,1-x.l)*.9);
    double sd=(d.h-d.l)/std::max((1./p),d.h);
    if(rotation){sx=(x.h-x.l)/std::max(.0001,std::min(x.h,1-x.l)*.9);sd=(d.h-d.l)/std::max(.005,d.h);}
    double sh=(h.h-h.l)/std::max(.025,h.h);
    sx*=5;sd*=3;sh*=std::max(.9,11*h.h);
    double scale=max(sx,max(sd,sh));
    double score=-10;
    if(scale<2.1 || dep>22){
        ++attempt;
        if(P.Inv.h<.96){
            double step=(x.l>.5 || h.h>.3)?.125:.25;
            score=integrate(P,step);
            if(score<.003 && (score>-.6 ||scale<.3) && scale<1.7) score=integrate(P,step/2);
            if(score<.003 && (score>-.3||scale<.1) && scale<.7) score=integrate(P,step/4);
            if(score<.003 && scale<.04) score=integrate(P,step/8);
        }
        if(score>.003){
            ++leaf;maxdep=max(maxdep,dep);minsc=min(minsc,score);
            return true;
        }
    }
    if(dep>50){
        std::cerr<<"FAIL p="<<p<<" x "<<x<<" h "<<h<<" d "<<d<<" e "<<P.e<<" W "<<P.W<<" Inv "<<P.Inv<<" score "<<score<<std::endl;
        return false;
    }
    I *a=sx>=max(sh,sd)?&x:sh>=sd?&h:&d;
    double u=(a->l+a->h)*.5,w=a->h;
    a->h=u;
    if(!cover(p,x,h,d,dep+1))return false;
    a->l=u;a->h=w;
    return cover(p,x,h,d,dep+1);
    }catch(Split&){
        std::cerr<<"Split p="<<p<<" x "<<x<<" h "<<h<<" d "<<d<<std::endl;
        return false;
    }
}
}
int main(int argc,char**argv){
    using namespace edge;
    static_assert(std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits==53);
    if(std::fegetround()!=FE_TONEAREST||argc!=2)return 2;
    int p=atoi(argv[1]);
    if(p<4||p>9)return 3;
    double hs[]={0x1p-30,.015625,.03125,.0625,.125,.25,.5};
    double ds[]={0,.125,.25,.5,1,2,4,8,16,32,64,128,256,512,1024,2048,4096};
    for(int i=0;i<6;i++){
      for(int j=0;j<16;j++){
       rotation=false;
       if(!cover(p,I(0,.16),I(hs[i],hs[i+1]),I(ds[j],ds[j+1])))return 3;
      }
      rotation=true;
      if(!cover(p,I(.0002,.16),I(hs[i],hs[i+1]),I(0,.75)))return 3;
      std::cout<<"PASS "<<p<<" hgroup "<<i<<" leaves "<<leaf<<" pruned "<<pruned<<" depth "<<maxdep<<" attempts "<<attempt<<" nodes "<<nodes_checked<<" margin "<<minsc<<std::endl;
    }
}
