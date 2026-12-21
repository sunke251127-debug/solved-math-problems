// v=0, 8<=t<=64, be>=1, 200<=lambda<=100*k^2. See 07-structure-integral.md.
// Reuse the outward intervals, exp, sinc and cosine from the earlier certificate.
#define SINGLE_WEIGHT 1
#include "window_high.cpp"
#undef SINGLE_WEIGHT
// The single-weight hooks are unreachable in this checker.
static I single_target(I){throw Split{};}
static I single_bound(Param&){throw Split{};}

namespace continuous_test {
struct C{
    I x,y;
    C(I a,I b):x(a),y(b){}
    C():x(0),y(0){}
};
inline C operator+(C a,C b){return {a.x+b.x,a.y+b.y};}
inline C operator-(C a,C b){return {a.x-b.x,a.y-b.y};}
inline C operator-(C a){return {-a.x,-a.y};}
inline C operator+(C a,I b){return {a.x+b,a.y};}
inline C operator+(I a,C b){return b+a;}
inline C operator-(C a,I b){return {a.x-b,a.y};}
inline C operator-(I a,C b){return {a-b.x,-b.y};}
inline C operator*(I a,C b){return {a*b.x,a*b.y};}
inline C operator*(C a,I b){return b*a;}
inline C operator*(C a,C b){return {a.x*b.x-a.y*b.y,a.x*b.y+a.y*b.x};}
inline C operator/(C a,I b){return {a.x/b,a.y/b};}
inline C conj(C a){return {a.x,-a.y};}
inline C square(C a){return {sq(a.x)-sq(a.y),2*a.x*a.y};}
inline I norm(C a){return sq(a.x)+sq(a.y);}
inline C inv(C a){return conj(a)/norm(a);}
inline C operator/(C a,C b){return a*inv(b);}
inline C operator/(I a,C b){return a*inv(b);}
inline C cr(C a){I d=rt((a.x+rt(norm(a)))/2);return {d,a.y/(2*d)};}
inline I sym(double b){return {-b,b};}
inline C disk(I bound){return {sym(bound.h),sym(bound.h)};}
inline C inter(C a,C b){return {meet(a.x,b.x),meet(a.y,b.y)};}
// Only upper endpoints are needed when the exponent exceeds 60.
inline I aminus(I a){
    if(a.l>60)return {0,1e-25};
    if(a.h>60)return {0,eminus(I(a.l)).h};
    return eminus(a);
}
inline C phase(I p){
    if(p.h-p.l>=2||mag(p)>500)return disk(1);
    Trig g=trig(p);
    return {g.e,meet(g.s*p,{-1,1})};
}
inline C ell(C a){
    // (a-log(1+a))/a²
    C B=inv(2+a),u=a*B,f=square(u);
    I p=norm(u);check(p.h<.67);
    int n=p.h<.01?2:p.h<.08?4:p.h<.25?7:15;
    C r=disk(I(1)/((2*n+3)*(1-p)));
    for(int j=n-1;j>=0;--j) r=I(1)/(2*j+3)+f*r;
    return B-2*u*square(B)*r;
}
std::ostream&operator<<(std::ostream& os,I x){return os<<"["<<x.l<<","<<x.h<<"]";}
// Ordering is I,C,S,D*I,D*C,D*S. A row bound gives factors 1,2r,sqrt(r).
using Six=std::array<I,6>;
using M3=std::array<Six,3>;
inline Six err(I a,I b,I c,I d,I f,I g){
    return {sym(a.h),sym(b.h),sym(c.h),sym(d.h),sym(f.h),sym(g.h)};
}
inline Six err(I a,I b,I k){
    return err(a,2*sq(k)*a,k*a,b,2*sq(k)*b,k*b);
}
inline void narrow(Six &a,const Six& b){
    for(int i=0;i<6;++i)a[i]=meet(a[i],b[i]);
}
inline Six sum(Six a,const Six& b){
    for(int i=0;i<6;++i)a[i]=a[i]+b[i];
    return a;
}
} // namespace continuous_test

#ifndef TWO_STRUCTURE_HELPERS_ONLY
namespace continuous_test {
// The optional test also requires negative t derivative whenever G<=.8914.
static bool negative=false;
struct Param{
    I t,e,q,a,al,eta,ap,b,V,f,nu,mu,x,rootr,fr,lim;
    Param(I T,I E,I Q):t(T),e(E),q(Q){
        I d=eminus(t);d.l=max(0.,d.l);
        a=d/(1-d);al=t*a;eta=al*(t+al);ap=a*(1-t-al);b=t/2-1+al;
        nu=sq(e);mu=1-nu;mu.l=max(0.,mu.l);f=e*mu;
        V=1+e*(1-eta)+sq(b)*f;
        x=sq(q);rootr=q.l>0?1/q:I(0);  // used only for q.l>0
        fr=I(min(4096.,max(124.,(1/I(x.h)).l)));
        lim=400*nu*eta;
    }
};
// A frequency node, common to the three values m=0,1,2.
struct Context{
    Param &p;
    I t,e,q,a,al,eta,ap,b,f,nu,mu,fr;
    I h,w,hh,yy,ty;
    C z,E,E1,E2,Q,T,C0,Y,S,Z,A,L,P,U,Pt,At,Star;
    I coef,a0;
    Trig g;
    I p0,p1,dist;
    Context(Param& pp,I h0,I ty0=I(0)):
        p(pp),t(p.t),e(p.e),q(p.q),a(p.a),al(p.al),eta(p.eta),ap(p.ap),b(p.b),
        f(p.f),nu(p.nu),mu(p.mu),fr(p.fr),h(h0){
        hh=sq(h);yy=q*h;ty=t*yy;
        if(ty0.l>0){ty=meet(ty,ty0);yy=meet(yy,ty/t);}
        w=sq(yy);z={0,yy};T={1/(1+w),yy/(1+w)};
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
        coef=(.5+ap)/b;
        a0=(-1+al/2-ap*(1+t/2))/b;
        Star=H1+coef*(-T+(a+sq(a))*t*E1/C0);
        p0=1/(2+w)+e*(1-eta)/(2*(1+w));
        I yt=sq(Y.y);
        p1=I((p0+f*yt/(2*(w+1e-20))).l);
        I m0=b*(1-sq(b)*w/6)-yy/2;
        if(m0.l>0)p1=I(max(p1.l,(p0+.5*f*sq(m0)).l));
    }
    // Principal square root after factoring Q^2 from the discriminant.
    void regular(){
        C z1,B,B1,B2;
        C L0=1-z;
        C W=E*square(L0/C0);
        C W1=(E1*square(L0)-2+z+a*E1*(1+C0))/square(C0);
        C W2=(E2-2*E1+E+a*(2*E2-a*square(E1))+2*b*a*E1*(1+C0))/square(C0);
        if(yy.l>0){
            W1=inter(W1,C(W.y/yy,(1-W.x)/yy));
            W2=inter(W2,C(W1.y/yy,(2*b-W1.x)/yy));
        }
        Z=cr(1+mu*(W-1));z1=mu*W1/(1+Z);
        B=(e+Z)/(1+e);B1=z1/(1+e);
        B2=(1-e)*(W2-b*z1)/(1+Z);
        S=Q*B;A=B/Z;
        L=square(T)*(2-z-a*E1+C0*B1);
        P=2*ell(-z)-a*E2-sq(a)*square(E1)*ell(C0-1)+B2-square(B1)*ell(z*B1);
        Pt=e*Star/Z-coef*T;
        U=a0+z*Pt;
        At=z*e*(z*Star)*(Z-e)/square(Z);
        dist=norm(Z)*norm(Q);
    }
    // Principal square root after factoring exp(t*z) instead.
    void rotated(){
        C F={g.e,g.s*ty/2},F1={t*g.s/2,yy*sq(t)*g.c/4};
        C K1={-(1+2*a)*t*g.s/2,F1.y},K2={sq(t)*g.c/4,(1+2*a)*yy*t*sq(t)*g.d/8};
        C Y1=T*(1+K1), Y2=T*(K2-b);
        Z=cr(1+nu*(square(Y)-1));
        C Z1=nu*Y1*(Y+1)/(Z+1),Z2=nu*(2*Y2+square(Y1)+b*Z1)/(Z+1);
        C B=(e*Y+Z)/(1+e),B1=(e*Y1+Z1)/(1+e),B2=(e*Y2+Z2)/(1+e);
        S=F*B;A=B/Z;
        L=T*(1+F1+F*B1);P=ell(-z)+B2-square(B1)*ell(z*B1);
        Pt=e*Star*Y/Z-coef*T;
        U=a0+z*Pt;
        At=z*e*Y*(z*Star)*(Z-e*Y)/square(Z);
        dist=norm(Z);
    }
    // Whole-row, separated-root, and repeated-root estimates.
    Six crude(){
        I u=I(1)-1/fr;
        I g0=aminus(p0*hh*u);
        I k=p.rootr;
        if(q.l<=.000001) {
            I s=1e4*sq(t)*sq(sq(1+h))*aminus((ty.h<=1?p1:p0)*hh*u);
            return err(s,s,s,s,s,s);
        }
        I gamma=.5*hh+yy;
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
            narrow(res,err(3*sq(k)*g1,3*sq(sq(k))*(hh+yy)*g1,k));
        }
        return res;
    }
    // The chosen root is numbered first. Bound the other root absolutely.
    Six second(){
        I d=dist;I u=1-1/fr;
        I v0=rt(norm(S));
        I s0=(1-e)/((1+e)*v0);
        double m0=min(s0.h,1.);
        check(m0<.97);
        I gam=1-I(m0); // -log(s0)>=1-s0
        check((fr*gam).l>2);
        I aa=aminus(gam*(fr-1)+hh*u/(2+w))/rt(d);
        I beta=(.5*hh+yy)/d;
        return err(aa,beta*aa,rt(fr));
    }
    // Six integrands I,C,S,D*I,D*C,D*S for all m.
    void full(M3& out,bool rot,const Six& c){
        if(rot)rotated();else regular();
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
            Six s{J.x,(J*Fc).x,(J*Fs).x,(J*Dt).x,(J*Fct).x,(J*Fst).x};
            out[m]=sum(s,aux);
            narrow(out[m],c);J=J*T;
            Dt=Dt-coef*z*T;
            Fct=Fct-coef*z*T*Fc;Fst=Fst-coef*z*T*Fs;
        }
    }
    void compute(M3& out){
        Six c=crude();
        if(c[4].h>1e-6){
            // Near the second peak use the unrotated root first for the sign test.
            bool x0=e.h<.72 && (!negative || ty.h<3);
            try{full(out,x0,c);return;}catch(Split&){}
            try{full(out,!x0,c);return;}catch(Split&){}
        }
        for(auto &m:out)m=c;
    }
};
double evaluate(Param& p){
    I step=I(11)/100/rt(p.V.h);
    I tx=I(p.t.l)*p.q.l;
    bool fixed=tx.l>0 && (p.t*p.q).h<tx.l*1.2;
    I st=step;
    if(fixed)step=tx*step/(p.t*p.q);
    int n=int(17./step.l)+1;
    check(step.l>0 && (n*step).l>=17 && (step*1.21).l>=st.h);
    M3 a{};
    // At h=0 the second root contributes at most 1e-8 after the half weight.
    for(auto &m:a){m[0]=.5+sym(1e-8);m[1]=m[2]=sym(1e-8);}
    for(int j=1;j<=n;j++){
        // A block may be enclosed at once by a uniform real-axis majorant.
        if(j>=46 && j+5<=n){
            int len=min(j/6,n-j);
            I hx=I(j,j+len)*step,Y=hx*p.q,W=sq(Y);
            I x0=1/(2+W)+p.e*(1-p.eta)/(2*(1+W));
            I w0=p.b*(1-sq(p.b)*W/6)-Y/2;
            if((Y*p.t).h<=1&&w0.l>0)x0=x0+p.f*sq(w0)/2;
            I ex=x0*sq(hx)*(1-1/p.fr);
            if(ex.l>20){
                I u=1e4*sq(p.t)*sq(sq(1+hx))*aminus(ex);
                if(u.h<1e-5){
                    for(auto& row:a)for(auto& v: row)v=v+sym(((len+1)*u).h);
                    j+=len; continue;
                }
            }
        }
        Context c(p,j*step,fixed?tx*st*j:I(0));
        M3 out;c.compute(out);
        for(int i=0;i<3;++i)a[i]=sum(a[i],out[i]);
    }
    double result=1;
    for (int m=0;m<3;m++){
        // All ratios are unchanged by the common scale st / step.
        Six b;for(int i=0;i<6;i++)b[i]=a[m][i]*st+sym(2e-6);
        if(b[0].l<=0)return -100;
        I c=b[1]/b[0];
        const double cap=(I(45)/100).h;
        if(c.l>cap){result=min(result,c.l-cap);continue;}
        c.h=min(c.h,cap);
        I s=b[2]/b[0],dt=(b[4]-c*b[3])/b[0],ds=(b[5]-s*b[3])/b[0];
        I k=m==0?I(1):1+p.x;
        I g=k*(2*c-p.x*sq(c)+sq(s)),gt=2*k*((1-p.x*c)*dt+s*ds);
        double derivative=(gt+I(83)*p.b/(100*p.t)).l;
        if(negative)derivative=min(derivative,-gt.h);
        result=min(result,max((g-I(892)/1000).l,derivative));
    }
    return result;
}
}

using continuous_test::operator<<;
long long attempts=0,leaves=0,discard=0;
double minscore=1;
void cover(I t,I e,I q,int depth=0){
    continuous_test::Param p(t,e,q);
    if((e*p.b).h<1||(sq(e)*(1+800*p.eta)).l>1||(sq(p.x)*p.mu).l>p.lim.h||p.x.l>(I(1)/124).h){++discard;return;}
    double dt=(t.h-t.l)/(.04*t.h);
    double de=(e.h-e.l)/min(.045,(1.04-e.h)*.23);
    double dq=(q.h-q.l)/max(.006,.09*q.l);
    if(t.l<11) {dt*=1.65;de*=1.5;dq*=1.4;}
    if(e.h>.95 && e.l<.999 && q.h>.05){dq*=1.2;de*=1.7;}
    if(e.l>.999) {dt*=.3;dq*=.55;}
    double score=-1;double scale=max(max(dt,de),dq);
    if(scale<=1.5 || (t.l>=30&&scale<=2.5)){
        ++attempts;
        try{score=continuous_test::evaluate(p);}catch(Split&){}
        if(score>0){minscore=min(minscore,score); ++leaves; return;}
    }
    if(depth>=50){
        std::cerr<<std::setprecision(15)<<"failed "<<t<<e<<q<<" score "<<score<<" leaves "<<leaves<<" attempts "<<attempts<<"\n";
        exit(2);
    }
    I *a=&t;
    if(de>=max(dt,dq))a=&e;
    else if(dq>dt)a=&q;
    double m=(a->l+a->h)*.5,z=a->h;
    a->h=m;cover(t,e,q,depth+1);
    a->l=m;a->h=z;cover(t,e,q,depth+1);
}
int main(int argc,char**argv){
    static_assert(std::numeric_limits<double>::is_iec559 &&
                  std::numeric_limits<double>::digits==53);
    if(argc==4 && std::string(argv[3])=="negative") continuous_test::negative=true;
    if(std::fegetround()!=FE_TONEAREST || (!continuous_test::negative && argc!=3)) return 2;
    int l=std::atoi(argv[1]),u=std::atoi(argv[2]);
    if(l<8 || u>64 || u<=l)return 3;
    if(sq(I(.09)).l<=(I(1)/124).h)return 4;
    cover(I(l,u),I(0,1),I(0,.09));
    std::cout<<std::setprecision(9)<<(continuous_test::negative?"NEGATIVE ":"PASS ")
             <<l<<" "<<u<<" leaves "<<leaves
             <<" attempts "<<attempts<<" skip "<<discard<<" margin "<<minscore<<"\n";
}
#endif
