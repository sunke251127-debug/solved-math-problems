// Certified series for the normalized integrand. s = i*y.
// The analytic disc |s| <= 1/6 and Cauchy bounds are proved in 03-window-high.md.
static I disc=6;
struct SmallArc {
    static constexpr double BN=bridge?10:5,AN=bridge?100:15,CN=bridge?100000000:40000;
    static constexpr int N=bridge?68:52, D=N+2;
    struct Series {
        I c[D+1];
        I& operator[](int i){return c[i];}
        I operator[](int i)const{return c[i];}
        I eval(int k,double bound)const{
            // Transform s^k times a smooth function, taking its real or imaginary part.
            int last=N-(k&1);
            I a=c[last];
            for(int j=last-2;j>=k;j-=2)a=c[j]-w*a;
            I h=w*sq(disc);
            check(h.l>=-1e-10 && h.h<.531);
            I e=1;
            for(int j=0;j<(last+2-k)/2;++j)e=e*h;
            for(int j=0;j<k;++j)e=e*disc;
            double r=(bound*e/(1-h)).h;
            return a+I(-r,r);
        }
    };
    static I mul(const Series& a,const Series& b,int n){
        I s=0;
        for(int j=0;j<=n;++j)s=s+a[j]*b[n-j];
        return s;
    }
    static Series prod(const Series& a,const Series& b){
        Series q;
        for(int j=0;j<=D;++j)q[j]=mul(a,b,j);
        return q;
    }
    static Series ex(const Series& a,int sign=1){
        // exp(sign*integral a)
        Series q;q[0]=1;
        for(int i=1;i<=D;++i)q[i]=sign*mul(q,a,i-1)/i;
        return q;
    }
    Series A[3],B[3],logR;
    bool active,near,extended;
    explicit SmallArc(Param& p){
        near=p.t.l>=9 && p.t.h<=16 && p.H.h<=.65 && p.e.l>=.5;
        if(bridge)near=p.t.l>=8 && p.t.h<=16 && p.H.h<=.27 && p.e.l>=.4;
        active=!p.far; extended=false;
        disc=near?I(6):I(max(1.8,hi(p.t.h/2.5)));
        if(bridge&&near)disc=extend_lo((I(p.t.h)-1.5)*20/51,3);
#ifdef RECOVERY_HIGH
        if(p.t.h>64||p.e.h<=.001001){active=near=false;return;}
#endif
        if(!active)return;
        if(!near && p.t.l>=8 && p.e.l>.84){
            I b=(1-sq(p.e))/sq(p.e);
            for(double r:{.5,.44,.38,.33,.30,.27,.24,.21,.185,.16,.145,.13,.12,.11,.10,.09,.08,.07,.06}){
                if(r*disc.l<=1.0)break;
                I m=2+p.H+p.t*eminus(p.t.l/2)/(1-eminus(p.t.l/2));
                if(b.h<(I(2)/5*eminus((p.t+2*m)*r)).l){
                    disc=1/I(r);extended=true;break;
                }
            }
        }
        Series G,al,a,b,E,fs,M,g;
        G[0]=p.G;al[0]=p.alpha;E[0]=p.e;
        for(int i=0;i<=D;++i){
            a[i]=G[i]-al[i];
            b[i]=(i==0?p.t/2:I(0))-a[i];
            M[i]=G[i]+(i==0?p.t/2:I(0))-mul(b,E,i);
            if(i==D)break;
            logR[i+1]=M[i]/(i+1);
            g[i]=mul(E,E,i);
            // f=e-e^3; separate the highest Taylor coefficient before enclosing it.
            if(!i)fs[i]=p.f;
            else{
                I p2=0,p3=0;
                for(int j=1;j<i;++j){p2=p2+E[j]*E[i-j];p3=p3+(g[j]-2*E[0]*E[j])*E[i-j];}
                fs[i]=meet(E[i]-mul(g,E,i),(1-3*sq(E[0]))*E[i]-3*E[0]*p2-p3);
            }
            E[i+1]=-mul(b,fs,i)/(i+1);
            G[i+1]=i?(mul(G,G,i)-p.H*G[i])/(i+1):p.omega;
            al[i+1]=i?(p.t*al[i]+mul(al,al,i))/(i+1):p.eta;
        }
        logR[1]=p.M;logR[2]=p.V/2;
        Series Q;
        if(near){
        Series R=ex(M),Ri=ex(M,-1);
        // R(s)=exp(logR(s)); Q=(cosh(logR)-1)/s^2
        for(int i=0;i<=N;++i)Q[i]=(R[i+2]+Ri[i+2])/2;
        Q[0]=sq(p.M)/2;Q[1]=p.M*p.V/2;
        Q[2]=p.M*logR[3]+sq(p.V)/8+sq(sq(p.M))/24;
        }
        Series onU=ex(a,-1),EoverU=prod(E,onU);
        A[0][0]=1;
        for(int i=1;i<=N;++i){
            I c=E[i]/(1+p.e);
            A[0][i]=c+p.drift*(EoverU[i]/p.e-c);
        }
        G[0]=G[0]-1;
        Series split=ex(G);
        for(int m=0;m<3;++m){
            if(m)A[m]=prod(A[m-1],split);
            if(near)B[m]=prod(A[m],Q);
        }
    }

    bool ready()const{
        return active && (disc*y).h<.72;
    }
    Data bound(Param& p, I pmin)const{
        Data h={};
        double nr=near?BN:60, na=near?AN:1000000, nb=near?CN:5e11;
        h.L=logR.eval(4,nr);
        h.F=-logR.eval(3,nr);
        h.P=logR.eval(2,nr);
        h.P=meet(h.P,p.V/2-w*h.L);
        h.P.l=max(h.P.l,pmin.l);
        check(h.P.h>=h.P.l);
        if(!near){
            I d=p.M+w*h.F;
            I u=w*h.P;
            I e=1/expneg(u);
            Trig tr=trig(y*d);
            I co=meet(tr.e,1-w*sq(d)*tr.c);
            I coshc=I(.5,hi(e.h/2)),sinhc=I(1,e.h);
            I X=sq(d)*tr.c-w*sq(h.P)*coshc*co;
            I Y=h.P*sinhc*d*tr.s;
            I X2=h.F*(p.M+d)/2-sq(sq(d))*cos4(y*d)-sq(h.P)*coshc*co;
            X=meet(X,sq(p.M)/2+w*X2);
            for(int i=0;i<3;++i){
                auto& t=h.a[i];
                t.c=-A[i].eval(2,na); t.h=A[i].eval(1,na);
                t.bx=(1+w*t.c)*X-w*t.h*Y;
                t.bh=(1+w*t.c)*Y+t.h*X;
                t.bc=t.c*X+X2-t.h*Y;
            }
            return h;
        }
        for(int i=0;i<3;++i){
            auto& t=h.a[i];
            t.c=-A[i].eval(2,na); t.h=A[i].eval(1,na);
            t.bx=B[i].eval(0,nb);t.bh=B[i].eval(1,nb);
            t.bc=-B[i].eval(2,nb);
        }
        return h;
    }
    Data refine(Data h)const{
        if(!near || y.h>.11)return h;
        h.L=meet(h.L,logR.eval(4,BN));
        h.F=meet(h.F,-logR.eval(3,BN));
        h.P=meet(h.P,logR.eval(2,BN));
        for(int i=0;i<3;++i){
            auto& t=h.a[i];
            t.c=meet(t.c,-A[i].eval(2,AN)); t.h=meet(t.h,A[i].eval(1,AN));
            t.bx=meet(t.bx,B[i].eval(0,CN));t.bh=meet(t.bh,B[i].eval(1,CN));
            t.bc=meet(t.bc,-B[i].eval(2,CN));
        }
        return h;
    }
};
