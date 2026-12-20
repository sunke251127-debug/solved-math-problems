// Certified series for the normalized integrand. s = i*y.
// The analytic disc |s| <= 1/5 and Cauchy bounds are proved in 03-medium-high.md.
struct SmallArc {
    static constexpr int N=36, D=N+2;
    struct Series {
        I c[D+1];
        I& operator[](int i){return c[i];}
        I operator[](int i)const{return c[i];}
        I eval(int k,int bound)const{
            // Transform s^k times a smooth function, taking its real or imaginary part.
            int last=N-(k&1);
            I a=c[last];
            for(int j=last-2;j>=k;j-=2)a=c[j]-w*a;
            I h=w*25;
            check(h.l>=-1e-10 && h.h<.45);
            I e=1;
            for(int j=0;j<(last+2-k)/2;++j)e=e*h;
            for(int j=0;j<k;++j)e=e*5;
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
    bool active;
    explicit SmallArc(Param& p){
        active=p.t.l>=10 && p.t.h<=14 && p.H.h<=.1 && p.e.l>=.6;
        if(!active)return;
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
        Series R=ex(M),Ri=ex(M,-1),Q;
        // R(s)=exp(logR(s)); Q=(cosh(logR)-1)/s^2
        for(int i=0;i<=N;++i)Q[i]=(R[i+2]+Ri[i+2])/2;
        Q[0]=sq(p.M)/2;Q[1]=p.M*p.V/2;
        Q[2]=p.M*logR[3]+sq(p.V)/8+sq(sq(p.M))/24;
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
            B[m]=prod(A[m],Q);
        }
    }
    Data refine(Data h)const{
        if(!active || y.h>.133)return h;
        h.L=meet(h.L,logR.eval(4,4));
        h.F=meet(h.F,-logR.eval(3,4));
        h.P=meet(h.P,logR.eval(2,4));
        for(int i=0;i<3;++i){
            auto& t=h.a[i];
            t.c=meet(t.c,-A[i].eval(2,6)); t.h=meet(t.h,A[i].eval(1,6));
            t.bx=meet(t.bx,B[i].eval(0,8500));t.bh=meet(t.bh,B[i].eval(1,8500));
            t.bc=meet(t.bc,-B[i].eval(2,8500));
        }
        return h;
    }
};
