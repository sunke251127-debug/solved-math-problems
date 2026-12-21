#pragma once
#define TWO_STRUCTURE_HELPERS_ONLY
#include "two_structure_integral.cpp"
#undef TWO_STRUCTURE_HELPERS_ONLY
// Variables, divided differences and angular bounds in 24-arc.md and 24-error.md.
namespace cone {
using namespace continuous_test;
using namespace std;
static constexpr int KM=192;
static long long nodes0,nodes1,full,pass,skip0,calls;
static constexpr int offset=45;
static double best=1;
static int nlevel=7;
static double mainlow;
inline I positive(I a){return extend_lo(a,0);}
inline I power(I a,int n){
 I f=1;
 for(;n;n>>=1,a=sq(a))if(n&1)f=f*a;
 return positive(f);
}
inline I rootzero(I a){return {0.,(rt(I(max(a.h,1e-26))*1e20)/1e10).h};}
struct Param {
 int p;
 bool rot;
 I A,w,h,dd,cz,x,y,e,c,b,g,v0,xp1,S,sd,Q1,invY,om,e2,V,W,cf,mu,Inv,unit,delt,cap;
 bool need=true;
 Param(int p_,bool rot_,I AA,I ww,I hh):p(p_),rot(rot_),A(AA),w(ww),h(hh){
    c=I(p-2)/2;
    for(int it=0;it<3;it++){
        if(w.l>0)A.h=min(A.h,(I(.136)/w.l).h);
        double top=rot?.7001:.524;
        if(w.h<1)A.h=min(A.h,(I(top)/(1-I(w.h))).h);
        if(A.h<A.l){need=false;return;}
        if(A.l>0){w.h=min(w.h,(I(.136)/A.l).h);w.l=max(w.l,(1-I(top)/A.l).l);}
        if(w.h<w.l){need=false;return;}
        x=meet(A*w,I(0,.136));
        g=meet(1-w,I(0,1));
        if(rot){
            e=meet(A*g,I(0,top));e2=sq(e);om=1-e2;cf=g*om;
        }else{
            om=meet(A*g,I(0,top));e2=1-om;e=rt(e2);cf=g*e;
        }
        y=1-x;invY=1/y;
        xp1=power(x,p-1);sd=1-x*xp1;S=sd/y;
        Q1=invY-p*xp1/sd;
        v0=sq(invY)-p*p*xp1/sq(sd);
        b=c-x*Q1;
        mu=2+x*invY+c*(1-e)+e*x*Q1;
        W=w*(sq(invY)+e*v0)+cf*sq(b);
        I U=sq(invY)+e*v0,B=(rot?om:e)*sq(b);
        I vl=I(w.l)*U+(1-I(w.l))*B,vr=I(w.h)*U+(1-I(w.h))*B;
        W=meet(W,hull(vl,vr));
        V=meet(W*A,x*U+e*om*sq(b));
        V.l=max(V.l,0.);
        if(V.l>1e-16)h.h=min(h.h,rootzero(1/(KM*V)).h);
        if(h.l>1e-11 && W.l>0)A.h=min(A.h,(1/(KM*sq(I(h.l))*W)).h);
        if(A.h<A.l||h.h<h.l){need=false;return;}
        I z0=(p<=7?I(p*p)/6:I(p*p));
        // (1-e^2) S^2 <= z0 r^2 X^(p-2) e^2.
        if(p==4){
            I rhs=z0*sq(w*e)/sq(W);
            if((om*sq(S)*power(h,4)-rhs).l>0){need=false;return;}
            if(om.l>1e-15)h.h=min(h.h,rootzero(rootzero(rhs/(sq(S)*om))).h);
            if((2*sq(h)*W-w).l>0){need=false;return;}
            h.h=min(h.h,rootzero(w/W/2).h);
        }
        if(p==3){
            // (1-e^2) S^2 <= r^2 x e^2
            I rhs=rot?w*A*sq(g)/sq(W):w*e2/sq(W);
            I lhs=rot?om: g*sq(A);
            if((lhs*sq(S)*power(h,4)-rhs).l>0){need=false;return;}
            if(lhs.l>1e-15)h.h=min(h.h,rootzero(rootzero(rhs/(sq(S)*lhs))).h);
        }
        if(p>=5){
            I lim=z0*power(x,p-5)/sq(S);
            cz=sq(c)*lim;
            I rhs=lim*power(w,3)*e2/sq(W);
            // rot: f/A = g*(1-e^2); same inequality divided by A^3.
            // V^2 (1-e^2) <= lim X^3 e^2.
            I lhs=rot?om:g;
            I rr=rot?rhs*A:rhs;
            if((lhs*power(h,4)-rr).l>0){need=false;return;}
            if(lhs.l>1e-12)h.h=min(h.h,rootzero(rootzero(rr/lhs)).h);
        }
        // mu-2 >= (offset/r) for the shifted saddle.
        I excess=rot?(mu-2)/offset: A*(w*(invY+e*Q1)+g*c/(1+e))/offset;
        if(rot){
            if((excess-sq(h)*V).h<0){need=false;return;}
            if(V.l>1e-14)h.h=min(h.h,rootzero(excess/V).h);
        }else{
            I rel=(w*(invY+e*Q1)+g*c/(1+e))/(offset*W);
            h.h=min(h.h,rootzero(rel).h);
        }
        if(h.h<h.l){need=false;return;}
    }
    if(h.h<=0){need=false;return;}
    double hl=max(h.h,1e-11);
    double dx=positive(w/(W*sq(I(hl)))).l;
    // 1/h^2 <= 3d+cz*d^3
    if(p>=5){
      double a=1,b=1e9;
      if(dx<1e8){
        for(int i=0;i<35;i++){
          double m=(a+b)*.5;
          if(((3+cz*sq(I(m)))*I(m)*sq(I(hl))).h<1){a=m;dx=max(dx,a);}else b=m;
        }
      }
    }
    if(p>=5&&w.h>1e-9 && cz.l>1e-11){
        I r0=rot?om:g;
        I l1=cz*e2*w*(rot?A:I(1));
        if(l1.l>1e-9&&r0.l>.0001)dx=max(dx,rt(r0*sq(c)/l1).l);
    }
    dd=dx;
    Inv=V/sq(mu);
    delt=rot?(2*g)/(2*g+w*S*(1+e)):(2*e)/(2*e+x*S*(1+e));
    cap=1;
    I up=4*e2*power(x,p-2);
    I dn=sq(S)*om;
    if((dn-1e7*up).l>0)cap=.84;
    if((dn-1e9*up).l>0)cap=.61;
    if((dn-1e12*up).l>0)cap=.42;
    if((dn-1e15*up).l>0)cap=.32;
    unit=1/(1+e);
 }
};
inline C E0(Trig t,I a){return {t.e,meet(a*t.s,I(-1,1))};}
inline C E1(Trig t,I a){return {t.s,a*t.c};}
inline C E2(Trig t,I a){return {t.c,-a*t.d};}
inline I ee(I a){
    if(a.l>=117)return I(0,2e-51);
    if(a.l>55)return sq(sq(eminus(I(a.l)/4)));
    return aminus(a);
}
inline double block(Param&p,I q,int& mode){
  ++nodes0;
  mode=0;
  int n=p.p;I th=q*p.h;
  double top=n==4?1.57080:3.14160;
  if(th.l>top){mode=2;return 0;}
  I t=meet(th,I(0,top));
  if(q.l>=12){
     if((n*t).h<=1)return 0;
     t=meet(t,I((I(1)/n).l,3.14160));
  }
  I z2=sq(t),q2=sq(q),b=p.b;
  I e=p.e,x=p.x,y=p.y,om=p.om,cf=p.cf,inv=p.invY;
  I si=sq(trig(I(t.h)/2).s);
  I evar=p.v0;
  I kappa=sq(inv)*si;
  I v=b*t;
  I sv=(v.h<3.14?trig(v.h).s:trig(v).s);
  if(sv.h<0)sv=-sv;
  I sw=positive(b*sv-x*evar*t/2);
  if(n==4)sw=extend_lo(sw,(b*trig(I(t.h)).s).l);
  if(n==3)sw=extend_lo(sw,(b*trig(I(t.h)/2).s).l);
  I c0=evar*(1-(n-1)*(n-1)*z2/12);
  c0=extend_lo(c0,(si/sq(p.S)).l);
  I att=p.w*kappa/(2+kappa*x*z2)+e*p.w*c0/2+cf*sq(sw)/2;
  I a=positive(att/p.W);
  I expoBound=q2*a*(1-I(2)/KM);
  I decay=ee(expoBound);
  double crd=1e40;
  if(q.l>=12){
      I vz=positive(p.dd*z2*(kappa/(2+kappa*x*z2)+e*c0/2)*(1-I(2)/KM)
                    +q2*cf*sq(sw)/(2*p.W)*(1-I(2)/KM));
      if(vz.l>expoBound.l)decay=ee(vz);
      double mult=20;
      if(decay.h>1e-25){
         Trig te=trig(p.b*t);
         I er=x*evar*z2/2;
         I c1=positive(I(te.e.l>0?te.e.l:-te.e.h)-er);
         I d2=om+p.e2*(2*sq(c1)-1);
         if(d2.l>.26){
            bool sep=c1.l>.5;
            mult=(I(sep?4.05:8.1)/rt(d2)).h;
         }
      }
      double hl=max(p.h.l,(1/(n*I(q.h))).l);
      return -(mult*decay/sq(I(hl)*p.mu)).h;
  }
  if(p.h.l>1e-10)crd=(I(20)*decay/sq(I(p.h.l)*p.mu)).h;
  if(crd<1e-10)return -crd;
  mode=1;
  if(th.h>(n==4?1.57079:3.14159))return -crd;
  try{
    ++nodes1;
    C z(0,t);
    Trig tr=trig(t);
    C E=E0(tr,t),e1=E1(tr,t),e2=E2(tr,t);
    C U=continuous_test::inv(1-x*inv*z*e1);
    C U1=e1*U*inv,U2=(e2*U+x*U1)*inv;
    Trig tp=trig(n*t);
    C J1=-p.xp1*n*E1(tp,n*t)/p.sd,J2=-p.xp1*(n*n)*E2(tp,n*t)/p.sd;
    C Q1=U1+U*J1,Q2=U2+J2+x*U1*J1;
    C Q=1+x*z*Q1;
    C L0=e2*inv+x*sq(inv)*square(e1)*ell(-x*inv*z*e1);
    C Z0=p.w*L0;
    C D,G,GP,R,R1;
    I one=p.unit;
    if(p.rot){
        I d=-p.c;
        Trig tg=trig(d*t);
        C F=E0(tg,d*t),F1=d*E1(tg,d*t),F2=sq(d)*E2(tg,d*t);
        C A1=F1+x*F*Q1,A2=F2+x*(F*Q2+p.Q1*F1);
        C A=inter(1+z*A1,F*Q);
        A=inter(A,disk(1));
        C D0=cr(1+p.e2*z*A1*(1+A));
        C d1=e*A1*(1+A)/(1+D0);
        C d2=e*(2*A2+square(A1)+p.b*e*d1)/(1+D0);
        C g1=(A1+d1)*one,g2=(A2+d2)*one;
        C B=inter((e*A+D0)*one,1+z*e*g1);
        C Em=conj(F);
        D=Em*D0;G=Em*B;
        check(norm(D0).l>.01);
        I mag2=meet(norm(B),1+z2*e*(e*norm(g1)-2*g2.x));
        bool light=(n<=4||A.x.l>=.37);
        if(!light)check(((1-e)/(1+e)/rt(mag2)).h<.83);
        Z0=Z0+p.g*(g2-e*square(g1)*ell(e*z*g1));
        I f=p.c+2;Trig tz=trig(f*t);
        C F0=E0(tz,f*t);
        R=F0*U*B;
        R1=U*(f*E1(tz,f*t)*B+e*g1+x*inv*e1);
        R1=inter(R1,U*(p.mu+z*(sq(f)*E2(tz,f*t)*B+e*(f*g1+g2)+x*inv*e2)));
        GP=B/D0;
    }else{
        I f=n-2;Trig tf=trig(f*t);
        C E0a=E0(tf,f*t),E1a=f*E1(tf,f*t),E2a=sq(f)*E2(tf,f*t);
        C Qs=square(Q);
        C F1=(E1a-x*Q1*(1+Q))/Qs;
        C F2=(E2a-x*(2*Q2+x*square(Q1))-2*b*x*Q1*(1+Q))/Qs;
        C D0=cr(1+om*inter(E0a/Qs-1,z*F1));
        C d1=om*F1/(1+D0);
        C B=(e+D0)*one;
        C g1=one*F1/(1+D0);
        C g2=one*(F2-b*d1)/(1+D0);
        B=inter(B,1+om*z*g1);
        C T1=x*Q1+om*Q*g1,T2=x*Q2+om*(g2+x*Q1*g1);
        D=Q*D0;G=inter(Q*B,1+z*T1);
        check(norm(D).l>.01);
        I mag2=meet(norm(G),1+z2*(norm(T1)-2*T2.x));
        check(((1-e)/(1+e)/rt(mag2)).h<.83);
        Z0=Z0+p.w*(Q2-x*square(Q1)*ell(x*z*Q1))+p.g*(g2-om*square(g1)*ell(om*z*g1));
        R=square(E)*U*G;
        R1=U*(e1*(1+E)*G+T1+x*inv*e1);
        R1=inter(R1,U*(p.mu+z*((2*e2+square(e1))*G+2*T1+T2+x*inv*e2)));
        GP=B/D0;
    }
    C expo=q2*Z0/p.W;
    expo.x=meet(expo.x,I((a*q2).l,expo.x.h));
    C amp=(1-p.delt)*GP+p.delt*conj(E)/D;
    C T=U;
    C test=q2*square(R1/p.mu)/R;
    try{
        I omega=p.mu-p.A*t*Z0.y;
        I u=p.A*positive(Z0.x),a0=aminus(z2*u);
        I diff=u*I(a0.l,1), inv0=1/a0;
        Trig phi=trig(t*omega);
        C sharpen((a0+inv0)*sq(omega)*phi.c-z2*sq(diff)*inv0,(1+inv0)*t*diff*omega*phi.s);
        test=inter(test,q2*sharpen/sq(p.mu));
    }catch(Split&){}
    test=test-1.01*p.cap*p.Inv;
    C base=aminus(expo.x)*phase(-expo.y)*test;
    C A0=base*amp,A1=base*T*GP;
    double merit=min(min(A0.x.l,(A0*T).x.l),min(A1.x.l,(A1*T).x.l));
    mode=0;
    return p.h.l>1e-10?max(merit,-crd):merit;
  }catch(Split&){++full;return -crd;}
}


inline double tail(Param&p,double l,double r,double tol,int level=0){
   int md;
   double v=block(p,I(l,r),md);
   if(md==2||v>=-tol||level>=nlevel)return (I(v)*(I(r)-l)).l;
   double mid=(l+r)*.5;
   double a=tail(p,l,mid,tol,level+1);
   if(a< -2)return -1e40;
   return (I(a)+tail(p,mid,r,tol,level+1)).l;
}
double score(Param&p,double ds=0.125){
  mainlow=-1;
  I total=0;
  double q=0;int md=0;
  for(;q<12;){
      double step=(q<4?1:q<6?2:4)*ds;
      double v=block(p,I(q,q+step),md);
      if(v< -1e30)return -99;
      total=total+step*I(v);
      if(md==2)break;
      if(total.l< -3)return total.l;
      q+=step;
  }
  mainlow=total.l;
  if(md!=2 && total.l>0 && p.p>=5){
     double p2=p.p*p.p;
     if(p.dd.l<1200*p2){
        double qmin=max(12.,(1/(p.p*I(p.h.h))).l);
        double qmax=p.h.l>1e-10?min(0x1p36,(I(3.14160)/p.h.l).h):0x1p36;
        I d0=1200*p2;
        qmax=min(qmax,(I(3.14160)*rt(d0*(3+p.cz*sq(d0)))).h);
        for(q=qmin;q<qmax;){
            double h=min(2*q,qmax);
            double t=tail(p,q,h,1e-4/q);
            total=total+I(t);
            if(total.l< -3)break;
            q=h;
        }
     }
  }
  return total.l;
}
}
