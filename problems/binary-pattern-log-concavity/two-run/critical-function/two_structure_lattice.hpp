// Shared Fourier inversion, moments and derivative bounds for 09, 10 and 11.
// The independent drivers select pmin and the required row range before including this file.
#pragma once
#define TWO_STRUCTURE_HELPERS_ONLY
#include "two_structure_integral.cpp"
#undef TWO_STRUCTURE_HELPERS_ONLY

namespace lattice_test {
using namespace continuous_test;
// Finite lattice, with both prefix choices.
static_assert(pmin==250||pmin==55);
constexpr bool centered=pmin==55;
#ifdef TWO_STRUCTURE_SMALL_ROWS
constexpr bool boundedRows=true;
constexpr int rmin=34;
static_assert(centered);
#else
constexpr bool boundedRows=false;
constexpr int rmin=124;
#endif
constexpr double derivativePad=centered?.08:.02;
// Endpoint values for four monotone functions of H.
struct Endpoint { I dH,d2,om,g; };
Endpoint point(double h){
    I H(h), dh;
    if(h<.0001)dh=H/2+I(0,1)*sq(H)/12;
    else dh=H/(1-eminus(H))-1;
    I g=1+dh-H;
    return {dh,dh-H/2,(1+dh)*g,g};
}
inline I size1(C x){return I(mag(x.x))+mag(x.y);}
struct Param{
    bool need=true;
    C B2,phi2,dphi2;
    I H,dH,G0,omega,delta,g,k0,H4;
    // Values at z=0 of the three analytic remainders in X, log X, and D*log X.
    I b20,p20,s20;
    I t,e,q,a,al,eta,ap,b,V,f,nu,mu,x,rootr,fr,lim;
    Param(I T,I E,I Q,I v=I(0,1)):t(T),e(E),q(Q){
        I d=eminus(t);d.l=max(0.,d.l);
        a=d/(1-d);al=t*a;eta=al*(t+al);ap=a*(1-t-al);
        H=t*v/pmin; H.l=max(0.,H.l);
        if constexpr(centered){
            Endpoint u=point(H.l),w=point(H.h);
            dH=I(u.dH.l,w.dH.h); I d2=I(u.d2.l,w.d2.h);
            G0=1+dH;omega=I(w.om.l,u.om.h);g=I(w.g.l,u.g.h);
            H4=sq(sq(H));
            k0=I(max(.35,(omega*sq(1-sq(1.35*H)/6)).l));
            b=t/2-G0+al;
            I md=I(H.h); delta=I(0,(md/(g*(1-d)+md)).h);
            p20=(omega-1)/2;
            b20=p20+sq(dH)/2;
            s20=((1+(omega-eta)/b)*(1-omega)-omega*d2)/t;
        }else{
            dH=H/2+I(0,1)*sq(H)/12;
            G0=1+dH;omega=I((1-sq(H)/12).l,1);
            b=t/2-G0+al;
            I md=I(H.h); delta=I(0,(md/((1-md/2)*(1-d)+md)).h);
            B2=disk(.4*sq(H));
            phi2=disk(.065*sq(H));
            dphi2=disk(.2*sq(H)/t);
            k0=I(.943);
            g=1-H/2;
        }
        nu=sq(e);mu=1-nu;mu.l=max(0.,mu.l);f=e*mu;
        V=omega+e*(omega-eta)+sq(b)*f;
        x=sq(q);rootr=q.l>0?1/q:I(0);  // used only for q.l>0
        fr=I(min(4096.,max(double(rmin),(1/I(x.h)).l)));
        lim=400*nu*eta/sq(g);
        // Needed for lambda <= k^2/20 (11) or <= k^2/36 (10).
        if constexpr(centered)need=((boundedRows?5:9)*sq(x)*mu*sq(g)).l<=(nu*eta).h;
    }
};
// A frequency node, common to the three values m=0,1,2.
struct Context{
    Param &p;
    I t,e,q,a,al,eta,ap,b,f,nu,mu,fr;
    I h,w,hh,yy,ty;
    C z,E,E1,E2,Q,T,C0,Y,S,Z,A,L,P,U,Pt,At,Star;
    I coef,a0,tau,omega1;
    C T0,X,X1,chi,zeta,Dtlog,b2,phi2,dphi2;
    I k0;
    Trig g;
    I p0,p1,dist;
    Context(Param& pp,I h0,I ty0=I(0)):
        p(pp),t(p.t),e(p.e),q(p.q),a(p.a),al(p.al),eta(p.eta),ap(p.ap),b(p.b),
        f(p.f),nu(p.nu),mu(p.mu),fr(p.fr),h(h0){
        hh=sq(h);yy=q*h;ty=t*yy;
        if(ty0.l>0){ty=meet(ty,ty0);yy=meet(yy,ty/t);}
        w=sq(yy);z={0,yy};T0={1/(1+w),yy/(1+w)};
        if constexpr(centered){
            check(yy.h<=(boundedRows?4.65:2.68));
            // Bound the variation from z=0 by the log-sinh series.
            I U=p.H4*yy*(yy.h<=.1?.008:yy.h<=.5?.01:yy.h<=1?.015:yy.h<=1.5?.026:yy.h<=2?.053:.25);
            b2=p.b20+disk(U/p.g);
            phi2=p.p20+disk(U/4);
            dphi2=p.s20+disk(U/t);
        }else{
            check(yy.h<=3);
            b2=p.B2;phi2=p.phi2;dphi2=p.dphi2;
        }
        if constexpr(boundedRows)k0=I(max(.38,(p.omega*sq(1-sq(p.H*yy)/24)).l));
        else k0=p.k0;
        X1=p.dH+z*b2;X=1+z*X1;T=T0*X;
        g=trig(ty/2);
        I sin0=meet(g.s*ty/2,I(-1,1));
        C K={g.e,-(1+2*a)*sin0};
        Y=T*K;
        E=square(C(g.e,sin0));
        E.x=meet(E.x,1-2*sq(sin0)); E=inter(E,disk(1));
        I sinc=meet(g.s*g.e,I(-1,1)),cc=sq(g.s)/2,dd=(g.d*g.e-g.c)/4;
        E1={t*sinc,yy*sq(t)*cc};E2={sq(t)*cc,-yy*t*sq(t)*dd};
        if(yy.l>0){
            E1=inter(E1,C(E.y/yy,(1-E.x)/yy));
            E2=inter(E2,C(E1.y/yy,(t-E1.x)/yy));
        }
        C0=1-a*(E-1);Q=T*C0;
        C H1=a*((1+a)*E2-(1+ap)*E1)/C0;
        omega1=(p.omega-eta)/b;
        coef=(1+omega1)/t;
        tau=-(p.omega+omega1*p.G0)/t;
        zeta=-coef*T0+dphi2;
        Dtlog=z*(tau+z*zeta);
        a0=tau-omega1/2;
        Star=H1+coef*(a+sq(a))*t*E1/C0+zeta;
        p0=k0/(2+k0*w)+e*(k0-eta)/(2*(1+k0*w));
        I yt=sq(Y.y);
        p1=I((p0+f*yt/(2*(w+1e-20))).l);
        I m0=b*(1-sq(b)*w/6)-yy/2;
        if(m0.l>0)p1=I(max(p1.l,(p0+.5*f*sq(m0)).l));
    }
    // Principal square root after factoring Q^2 from the discriminant.
    void regular(){
        C z1,B,B1,B2;
        C L0=1-z;
        C Cx=X*C0,C1=X1*C0-a*E1,C2=b2*C0-p.dH*a*E1-a*E2;
        C W=E*square(L0/Cx);
        C W1=(E1*square(L0)-2+z-C1*(1+Cx))/square(Cx);
        C W2=(E2-2*E1+E-2*C2-square(C1)-2*b*C1*(1+Cx))/square(Cx);
        if(yy.l>0){
            W1=inter(W1,C(W.y/yy,(1-W.x)/yy));
            W2=inter(W2,C(W1.y/yy,(2*b-W1.x)/yy));
        }
        Z=cr(1+mu*(W-1));z1=mu*W1/(1+Z);
        B=(e+Z)/(1+e);B1=z1/(1+e);
        B2=(1-e)*(W2-b*z1)/(1+Z);
        S=Q*B;A=B/Z;
        L=square(T0)*(2-z+X1*Cx+C1+X*Cx*B1);
        P=2*(ell(-z)+phi2)-a*E2-sq(a)*square(E1)*ell(C0-1)+B2-square(B1)*ell(z*B1);
        chi=e/Z;
        dist=norm(Z)*norm(Q);
    }
    // Principal square root after factoring exp(t*z) instead.
    void rotated(){
        C F={g.e,g.s*ty/2},F1={t*g.s/2,yy*sq(t)*g.c/4};
        C K1={-(1+2*a)*t*g.s/2,F1.y},K2={sq(t)*g.c/4,(1+2*a)*yy*t*sq(t)*g.d/8};
        C K=1+z*K1;
        C Y1=T0*(1+X1*K+K1), Y2=T0*(b2*K+p.dH*K1+K2-b);
        Z=cr(1+nu*(square(Y)-1));
        C Z1=nu*Y1*(Y+1)/(Z+1),Z2=nu*(2*Y2+square(Y1)+b*Z1)/(Z+1);
        C B=(e*Y+Z)/(1+e),B1=(e*Y1+Z1)/(1+e),B2=(e*Y2+Z2)/(1+e);
        S=F*B;A=B/Z;
        L=T0*(1+X1*S+F1+F*B1);P=ell(-z)+phi2+B2-square(B1)*ell(z*B1);
        chi=e*Y/Z;
        dist=norm(Z);
    }
    // Restore the prefix amplitude and its derivative at fixed e.
    void complete(){
        Pt=chi*Star+zeta;
        U=a0+z*Pt;
        C dS=z*(-omega1/2+z*chi*Star);
        C V=1+(1-p.delta)*(S-1);
        At=square(z)*chi*(1-chi)*Star+(p.delta*((1-p.delta)*(p.G0-al)/t*(1-S)-dS))/V;
        A=A*(1+p.delta*(1-S)/S);
    }
    // Whole-row, separated-root, and repeated-root estimates.
    Six crude(){
        I u=I(1)-2/fr;
        I g0=aminus(p0*hh*u);
        I k=p.rootr;
        if(q.l<=.000001) {
            I s=1e4*sq(t)*sq(sq(1+h))*aminus((ty.h<=1?p1:p0)*hh*u);
            return err(s,s,s,s,s,s);
        }
        I gamma=.6*hh+2*yy+derivativePad;
        Six res=err(2*g0,2*gamma*g0,k);
        I sv=norm(1+nu*(square(Y)-1));
        I g1=aminus(p1*hh*u);
        if(sv.l>.00001){
            I dd=rt(sv);
            I z1=2/rt(dd);
            I v1=gamma/dd;
            narrow(res,err(z1*g1,z1*v1*g1,k));
        }
        if(sv.h<.12){
            narrow(res,err(3*sq(k)*g1,4*sq(sq(k))*(hh+yy+derivativePad)*g1,k));
        }
        return res;
    }
    // The chosen root is numbered first. Bound the other root absolutely.
    Six second(){
        I d=dist;I u=1-2/fr;
        I v0=rt(norm(S));
        I s0=(1-e)/((1+e)*v0);
        double m0=min(s0.h,1.);
        check(m0<.97);
        I gam=1-I(m0); // -log(s0)>=1-s0
        check((fr*gam).l>2);
        I aa=aminus(gam*(fr-1)+k0*hh*u/(2+k0*w))/rt(d);
        I beta=(.6*hh+2*yy+derivativePad)/d;
        return err(aa,beta*aa,rt(fr));
    }
    // Six integrands I,C,S,D*I,D*C,D*S for all m.
    void full(M3& out,M3& moments,bool rot,const Six& c){
        if(rot)rotated();else regular();
        complete();
        C R=T*S;
        if(yy.l>0)L=inter(L,C(R.y/yy,(1-R.x)/yy));
        C D=inv(R);
        I p2=hh*P.x;p2.l=max((p1*hh).l,p2.l);
        check(p2.l<=p2.h);
        I aa=aminus(p2);
        C J=A*aa*phase(-hh*P.y);
        C Dt=At-hh*Pt;
        C Fc=.5*hh*square(L)*D;
        C Fs=.5*C(0,h)*L*(1+D);
        C Fct=Fc*Dt+.5*hh*L*U*(1+D);
        C Fst=Fs*Dt+.5*C(0,h)*U*(R+D);
        Six aux=second();
        for(int m=0;m<3;++m){
            // Both signs of the shift are included in ph.
            std::array<C,3> val{J,J*Fc,J*Fs};
            Six s{J.x,val[1].x,val[2].x,(J*Dt).x,(J*Fct).x,(J*Fst).x};
            out[m]=sum(s,aux);
            narrow(out[m],c);
            if(!centered || (p.need && p.t.h>8))for(int i=0;i<3;i++){
                I v=min(c[i].h,(size1(val[i])+aux[i].h).h);
                I ph=sym((p.H*q*h*v).h);
                I h1=meet(val[i].y+sym(aux[i].h),c[i]);
                moments[m][i]=(h1+ph)*h;
                moments[m][i+3]=-(out[m][i]+ph)*hh;
            }
            J=J*T;
            Dt=Dt+Dtlog;
            Fct=Fct+Dtlog*Fc;Fst=Fst+Dtlog*Fs;
        }
    }
    void compute(M3& out,M3& moments){
        Six c=crude();
        if((boundedRows&&!p.need ? c[1].h : c[4].h)>1e-6){
            // Near the second peak use the unrotated root first.
            bool x0=e.h<.72 && ty.h<3;
            try{full(out,moments,x0,c);return;}catch(Split&){}
            try{full(out,moments,!x0,c);return;}catch(Split&){}
        }
        for(int m=0;m<3;m++){
            out[m]=c;
            for(int i=0;i<3;i++){
                moments[m][i]=c[i]*h;moments[m][i+3]=c[i]*hh;
            }
        }
    }
};
#ifndef TWO_STRUCTURE_SMALL_ROWS
double evaluate(Param& p){
    I k0=p.k0;
    const bool early=(p.mu*sq(p.g)).l<=((centered?8000:472)*p.nu*p.eta).h;
    I step=I(11)/100/rt(p.V.h);
    I tx=I(p.t.l)*p.q.l;
    bool fixed=tx.l>0 && (p.t*p.q).h<tx.l*1.2;
    I st=step;
    if(fixed)step=tx*step/(p.t*p.q);
    int n;
    if constexpr(centered){
        n=int(29./step.l)+1;
        if(((n+.5)*step*p.q).h>2.68){fixed=false;step=st;n=int(29./step.l)+1;}
        check(step.l>0&&(n*step).l>=29&&(step*1.21).l>=st.h&&((n+.5)*step*p.q).h<2.68);
    }else{
        n=int(22./step.l)+1;
        check(step.l>0 && (n*step).l>=22 && (step*1.21).l>=st.h && ((n+.5)*step).h<27);
    }
    M3 a{},moments{};
    // At h=0 the second root contributes at most 1e-7 after the half weight.
    for(auto &m:a){for(auto &u:m)u=sym(1e-7);m[0]=m[0]+.5;}
    for(int j=1;j<=n;j++){
        // A block may be enclosed at once by a uniform real-axis majorant.
        if(j>=46 && j+5<=n){
            int len=min(j/6,n-j);
            I hx=I(j,j+len)*step,Y=hx*p.q,W=sq(Y);
            I x0=k0/(2+k0*W)+p.e*(k0-p.eta)/(2*(1+k0*W));
            I w0=p.b*(1-sq(p.b)*W/6)-Y/2;
            if((Y*p.t).h<=1&&w0.l>0)x0=x0+p.f*sq(w0)/2;
            I ex=x0*sq(hx)*(1-2/p.fr);
            if(ex.l>20){
                I u=1e4*sq(p.t)*sq(sq(1+hx))*aminus(ex);
                if(u.h<1e-5){
                    for(auto& row:moments)for(auto& v:row)v=v+sym(((len+1)*sq(1+hx)*u).h);
                    for(auto& row:a)for(auto& v: row)v=v+sym(((len+1)*u).h);
                    j+=len; continue;
                }
            }
        }
        Context c(p,j*step,fixed?tx*st*j:I(0));
        M3 out,mo;c.compute(out,mo);
        for(int i=0;i<3;++i){a[i]=sum(a[i],out[i]);moments[i]=sum(moments[i],mo[i]);}
    }
    double result=1;
    for (int m=0;m<3;m++){
        // All ratios are unchanged by the common scale st / step.
        Six b;for(int i=0;i<6;i++)b[i]=a[m][i]*st+sym(2e-6);
        if(b[0].l<=0)return -100;
        I c=b[1]/b[0];
        const double cap=(I(51)/100).h;
        if(c.l>cap){result=min(result,c.l-cap);continue;}
        c.h=min(c.h,cap);
        I s=b[2]/b[0],dt=(b[4]-c*b[3])/b[0],ds=(b[5]-s*b[3])/b[0];
        I k=m==0?I(1):1+p.x;
        I g=k*(2*c-p.x*sq(c)+sq(s)),gt=2*k*((1-p.x*c)*dt+s*ds);
        if(p.t.h<=8 || (early && p.need && p.t.l>=earlyT)){
            result=min(result,(g-I(1)).l);continue;
        }
        // This check does not use either neighboring length.
        double positivity=(g-I(centered?1:8)/100).l;
        if(positivity<=0)return -10;
        result=min(result,positivity);
        if(!p.need)continue;
        // Signed quadrature for the first two phase derivatives, including all shifts.
        Six w;for(int i=0;i<6;i++)w[i]=moments[m][i]*st+sym(2e-6);
        I stepA=sym((p.H*p.q).h);
        I i0=b[0]+stepA*w[0];
        if(i0.l<=0)return -100;
        I zc=(b[1]+stepA*w[1])/i0,zs=(b[2]+stepA*w[2])/i0;
        I c1=(w[1]-zc*w[0])/i0,s1=(w[2]-zs*w[0])/i0;
        I c2=(w[4]-zc*w[3]-2*c1*w[0])/i0,s2=(w[5]-zs*w[3]-2*s1*w[0])/i0;
        I curvature=2*k*((1-p.x*zc)*c2-p.x*sq(c1)+sq(s1)+zs*s2);
        curvature=I(max(0.,curvature.h));
        // Uniform one-sided derivative implications.
        I error=curvature/pmin;
        error.h=min(error.h,(curvature*(p.omega+p.e*(p.omega-p.eta))*p.H/(2*p.t)).h);
        error.l=0;
        I rate=2*p.b/p.t;
        double lower=(gt-error+rate/(centered?4:5)).l;
        double upper=(-gt-error-(early ? 3*rate/(centered?100:50) : rate/1000)).l;
        result=min(result,max((g-I(1)).l,min(lower,upper)));
    }
    return result;
}
#endif
} // namespace lattice_test
