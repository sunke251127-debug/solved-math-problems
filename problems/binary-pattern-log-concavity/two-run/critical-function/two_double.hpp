#pragma once
// At p=2 scale the angle with d=rX and the gap with X. See 20-arc.md.
#include "two_shallow.hpp"
namespace shallow {
namespace edge2 {
static I X;
struct Param {
    I G,y,e,ratio,E[3],rat[3],pow2,mu,rho,Y;
    Weight nu;
    bool main;
    Param(I x,I z,I ur,bool pure,I mix=I(0,1)):main(pure){
        X=x;u=ur;q=sqrt0(u);
        I v=u*X;
        G=1/(1-X);
        if(pure){
            e=z;nu={mix,0};
            return;
        }
        y=z;e=meet(y*v/(1+v),I(0,.08)); Y=y/(1+v);
        nu.x=(2*y*u)/((1+v)*(1+X)*(1+e)+2*y*u);
        nu.d=-(1-e)/2*nu.x*(1-nu.x);
        I e2=sqr0(e);
        ratio=1+e2*(I(1)/3+e2*(I(1)/5+e2*(I(1)/7+e2/(9*(1-e2))*I(0,1))));
        pow2=(1+e)/(1-e);
        for(int i=0;i<3;i++){
            rat[i]=1+(i-1)*v/(1+v);
            E[i]=meet(eminus(2*y*ratio*rat[i]),I(0,1));
        }
        rho=4*E[1]/(sq(1+E[1])-e2*sq(1-E[1]));
        mu=y*(1+E[1])/(1-E[1])-e2;
    }
};
struct Knot{
    I h,h2;
    Z beta,T0,tm,raw,L,C,Zc,WWc;
    D Rr,Ri;
    ZW P,posit[2];
    WW c0,c1;
    WW negamp[2][3];
    Z before[3];
    Z center(const Param&p){
        I a=q*h/2;
        I S=sqr0(I(trig(a.h).s.l,trig(max(0.,a.l)).s.h));
        I f=sq(p.G)*h2*S,x=X*u*f;
        I y0=I((I(x.l)/(2+I(x.l))).l,(I(x.h)/(2+I(x.h))).h);
        I z=sqr0(y0);
        I L0=2/(2+x)*(1+z*(I(1)/3+z*(I(1)/5+I(0,1)*z/(7*(1-z)))));
        I A=-f*L0/2;
        I inner=I(S.l,1)/3*I((1/(1+X*u*sq(p.G)*h2)).l,1);
        I B=-(p.G-.5)*sq(p.G)*h*h2*inner;
        return Z(A,B);
    }
    void init(const Param&p){
        beta=center(p);
        T0=ze(X*u*beta+Z(0,h*p.G));
        tm=ze(Z(0,-h));
        Trig ty0=trig(h*q);
        I V0=h/(1+X);
        Z Tn(-ty0.c*h*V0,ty0.d*h2*V0);
        I e=p.e,e2=sqr0(e);
        Z vv=X*(u*Tn+Z(0,V0));
        vv.x=rebox(vv.x,I(-.24,0));
        I cn[25];cn[0]=1;cn[1]=-e2;
        for(int i=1;i<24;i++)cn[i+1]=-e2*((2*i+1)*cn[i]+i*cn[i-1])/(i+1);
        Z P1,P2;
        for(int i=24;i>=2;i--){
            P1=Z(cn[i],0)+vv*P1;
            P2=Z(cn[i]/(i+1),0)+vv*P2;
        }
        Z err0(sym(3e-14),sym(3e-12));
        P1=P1+err0;P2=P2+err0;
        D vy=D(V0)+u*Tn.y;
        Z r2=X*Z(u*dsq(Tn.x)-dsq(vy),2*Tn.x*vy);
        Z Cr=cn[1]*Tn+r2*P1;
        C=Z(1,X*cn[1]*V0)+X*u*Cr;
        Zc=Tn+r2*(Z(cn[1]/2,0)+vv*P2);
        raw=X*(Z(0,V0)+u*Zc);
        Z W1=D(-.5)*(Tn+Cr+Z(cn[1],0)*r2+vv*r2*P1);
        WWc=X*(Z(0,-(1-e2)*V0/2)+u*W1);
        L=I(.5)*(1-e2)*(Z(1,0)-zsq(C));
        Rr=X*(beta.x+e*Zc.x);
        Ri=h*(p.G+1)+u*X*beta.y+e*raw.y;
        I Y=p.Y;
        P={C*ze(beta+e*Zc),Z()};
        P.d=P.x*(L+Y*WWc);
        ZW add1={ze(e*raw),Z()};
        add1.d=e*add1.x*WWc;
        posit[0]=P*add1;
        posit[1]=P*(add1+p.nu*ZW{tm-add1.x,-add1.d});
        // C_i = Real positive amplitude times (R^i-1)/u
        T tr(Ri);
        D rm=dexp(-u*Rr),rp=dexp(u*Rr);
        D Gx=dsq(Ri)*tr.l;
        D ly=Ri*tr.s;
        W f(Rr*drel(u*Rr)*tr.c-Gx,ly*rp);
        W w0(X*W1.x,WWc.y);
        Z inv=rm*Z(tr.c,-ly);
        Z Ci=D(-.5)*inv*Z(u*dsq(f.x)-dsq(f.y),2*f.x*f.y);
        W Li=D(.5)*((Z(1)+inv)*f);
        c0={lower(Ci),-e*(WWc*Li)};
        c1={Li,e*((Z(1)-u*Ci)*w0)};
        if(p.main)return;
        Z base=ze(beta+Z(0,-Y*X*V0))*C;
        Z ti=T0*ze(Z(0,h));
        before[0]=base*ze(-X*u*beta-Z(0,(p.G+1)*h));before[1]=base;before[2]=base*ti;
        for(int i=0;i<3;i++){
           I g=p.rat[i],yi=p.y*g,zi=yi-e;
           D x=yi*raw.x,y=yi*raw.y;
           D f1=dexp(x),f2=dexp(-x);
           D ch=(f1+f2)/2,sh=(f1-f2)/2;
           D sr=(drel(x)+drel(-x))/2;
           T ty(y);
           W hyp(g*X*Zc.x*sr*ty.c,g*raw.y*ty.s*ch);
           Z hypc(ch*ty.c,sh*ty.s*y);
           WW co{D(-2)*hyp,D(-2)*g*(hypc*w0)};
           negamp[0][i]=co;
           Z m1=p.pow2*ze(-zi*raw),m2=ze(zi*raw);
           ZW exs={tm*(m1+m2),tm*((zi*WWc)*(m2-m1)-e*m1)};
           D b0=2/((1+u*X)*(1+X)*(1+e)+2*p.y*u);
           Weight bwt{-b0,(1-e)/2*b0*(1-p.nu.x)};
           negamp[1][i]=Weight{1-p.nu.x,-p.nu.d}*co+bwt*lower(exs);
        }
    }
    Knot(const Param&p,I freq):h(freq),h2(sqr0(h)){init(p);}
};

struct Total{
    Weight jp,C,L,F[3];
    void add(const Knot& k,int j,bool pure){
       int m[]={0,1,1,2};
       int b=(j<2)?1:0;
       Z w=j==3?zsq(k.T0):(j?k.T0:Z(1));
       ZW A=w*k.posit[b];
       jp=jp+component(A);
       C=C+dot(A,k.c0);
       if(pure)return;
       L=L+dot(A,k.c1);
       for(int i=0;i<3;i++){
           Z z=w*k.before[i];
           F[i]=F[i]+dot(ZW{z,z*k.L},k.negamp[b][i]);
       }
    }
};
struct Result{
    Weight plus,gap,lc[3]; D slope,even; bool goodEven=true;
    Result(const Param&p,int j,Total&t,D sf,I prec,bool show){
       I a=p.y,z=p.e;
       Weight one={1,0};
       Weight P=err(sf*t.jp,prec.h),C=err(sf*t.C,prec.h),L=err(sf*t.L,prec.h);
       if(show)cerr<<"J "<<P<<" C "<<C<<" L "<<L<<"\n";
       check(P.x.x.l>0); C=C/P; L=L/P;
       I v=u*X; D b=1+(j?v:I(0));
       plus=b*(D(2)*C-u*(C*C-L*L));
       Weight r[3];
       D eh[3];
       for(int i=0;i<3;i++){
           Weight jp=P*(one+u*(D(i-1)*L-C*Weight{double(i==1?0:1),0}));
           Weight nl=err((dt?sf:sf*p.E[i])*t.F[i],prec.h);
           if(show)cerr<<"n "<<i<<" "<<nl<<" p "<<jp<<"\n";
           check(jp.x.x.l>0);
           lc[i]=nl/jp;
           I E=p.E[i],ei=a*p.rat[i];
           I coeff;
           if(i==1){
               auto v=[&](double a1,double b){
                   if(a1<.001)return I((I(.5)/b-a1).l,(I(.5)/b).h);
                   I w=eminus(2*I(a1)*b);return a1*w/(1-w);
               };
               coeff=I(v(a.h,p.ratio.h).l,v(a.l,p.ratio.l).h);
           }else coeff=a*E/(1+E);
           I dX=(a.l<.01&&i==1)?I(0,1):ei/(1+(i==1?-E:E));
           if(i==1)dX=a+coeff;
           if(!dt)coeff=i==1?dX:a/(1+E);
           r[i]=coeff*Weight{lc[i].x,lc[i].d+dX*lc[i].x};
           I vec=a*lc[i].x.x;
           if((1+u*vec).l<=0)goodEven=false;
           I bound=dt?-vec-I(1)/u.h:-vec-E/I(u.h);
           eh[i]=I(0,((dt?E:I(1))*max(0.,bound.h)).h);
       }
       check((one-u*r[1]).x.x.l>0);
       Weight fac=(r[0]+r[2]+D(2)*r[1]+u*(r[0]*r[2]-r[1]*r[1]))/((one-u*r[1])*(one-u*r[1]));
       Weight rho={p.rho,p.mu*p.rho*(1-p.rho)};
       gap=plus-Weight{X*(1+v)/(1+2*v),0}+(j==0?D(X)*rho:Weight{})-(Weight{b,0}-u*plus)*fac;
       slope=(p.mu*(1-p.rho)-(dt?0:.5))*gap.x-gap.d;
       check((1-u*eh[1]).x.l>0);
       D eb=(eh[0]+eh[2]+2*eh[1]+u*eh[0]*eh[2])/dsq(1-u*eh[1]);
       even=plus.x-X*(1+v)/(1+2*v)-(b-u*plus.x)*eb;
    }
};
}
}
