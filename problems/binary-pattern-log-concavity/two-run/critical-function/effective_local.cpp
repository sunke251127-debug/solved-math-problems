// Interval proof for 114..383 on the lattice. See 03-effective-local.md.
// Polynomial trial quotients + residuals in length, activity and inverse pattern length.
#include <algorithm>
#include <array>
#include <cassert>
#include <cfenv>
#include <cmath>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <limits>
using namespace std;
#ifdef __FAST_MATH__
#error Strict evaluation needed
#endif
namespace local {
using D=long double;
constexpr int L=28,M=7;
constexpr D V=45.L/16777216;
constexpr D safety=1e-14L,scaleup=1e-13L,tiny=0x1p-80L;
D power(D x,int n){
    D a=1;
    for(;n>0;n>>=1,x=x*x)if(n&1)a*=x;
    return a;
}
D explim(D y){
    assert(0<=y&&y<650);
    return power(1/(1-y/1024),1024);
}
D elem[771][L/2+1];
void init(){
    elem[0][0]=1;
    for(int i=1;i<=770;++i){
        elem[i][0]=1;
        for(int j=1;j<=L/2;++j)elem[i][j]=elem[i-1][j]+(i-1)*V*elem[i-1][j-1];
    }
}
struct Split{};
void check(bool t){if(!t)throw Split{};}
template<int n>struct Poly{
    // row-major storage: X^i Y^j Z^h, i+j+2h<=n.
    static constexpr int count(int d){
        int a=0;
        for(int j=d;j>=0;j-=2)a+=(j+1)*(j+2)/2;
        return a;
    }
    static constexpr int dim=count(n);
    D a[dim]={};
    static int idx(int h,int i){
        const int d=n-2*h;
        return dim-count(d)+i*(d+1)-i*(i-1)/2;
    }
    D* line(int h,int i){return a+idx(h,i);}
    const D* line(int h,int i)const{return a+idx(h,i);}
    D norm(int start=0)const{
        D t=0;
        for(int i=start;i<dim;++i)t+=abs(a[i]);
        return t;
    }
    D c()const{return a[0];}
    D lower()const{
        D t=0;
        for(int i=0;i<=n;++i){
            const D* v=line(0,i);
            for(int j=0;j<=n-i;++j)t+=((i+j)&1)?-v[j]:v[j];
        }
        return t-norm(idx(1,0));
    }
};
struct Approx{
    Poly<M> p;
    D err;
    D top()const{return (1+scaleup)*(p.norm()+err)+tiny;}
};
D diag[15];
struct Row{
    Poly<L> b;
    D e[5]={},all[5]={},center,minval,rel,bnorm;
    Row(int i,int l,int ep,D x,D a,D z,D w){
#ifdef SINGLE_LOCAL
        assert(85<=i&&85<=l&&i<=385&&l<=385&&x>15&&x<94);
        assert(a>=0x1p-18L&&a<=.125L&&w>=0x1p-12L&&w<=4);
#ifdef TWO_INTERVAL
        assert(z>198&&z<225);
#else
        assert(z>70&&z<200);
#endif
#else
        assert(113<=i&&113<=l&&i<=385&&l<=385&&x>20&&x<94);
        assert(a>=0x1p-18L&&a<=.125L&&w>=0x1p-12L&&w<=1.5L);
        assert(z>70&&z<73);
#endif
        check(int(x-a)==int(x)&&x+a<=int(x)+1);
        D big=0,lost[5]={};
        for(int t=0;t<=ep;++t){
            const int s=i+l-t,r=i-t;
            D factor=t?(i+l)*V/x:1;
            for(int g=0;g<=min(r/2,int(x));++g){
                D Y[L+1]={1};
                for(int j=1;j<=min(g,L);++j)Y[j]=Y[j-1]*(g-j+1)*w/(z*j);
                const int d=s-2*g;
                D co=factor;
                D S=(d-1)*d*V/2;
                D q=power(1+w/z,g),qbig=power(1+10*w/z,g);
                for(int h=0;h<=min(r-2*g,int(x)-g);++h){
                    D v=x-g-h;
                    assert(v>0.0005L&&d>=110);
                    D T=co*power((v+a)/x,d)*q*explim(S/(v+a));

                    D A=d/(v+a);
                    const D mass[5]={T,T*A,T*A*A,T*g/z,T*(t+S/(v+a))/V};
                    for(int j=0;j<5;++j)all[j]+=mass[j];
                    if(T<0x1p-80L){
                        for(int j=0;j<5;++j)lost[j]+=mass[j];
                    }else{
                        big+=co*power((v+10*a)/x,d)*qbig*(t?100:1)*explim(100*S/(v+10*a));
                        D c0=co*power(v/x,d);
                        if(h&1)c0=-c0;
                        for(int p=0;2*(p+t)<=L;++p){
                            D c=c0*elem[d][p];
                            const int amax=L-2*(p+t);
                            for(int n=0;n<=amax;++n){
                                D* row=b.line(p+t,n);
                                for(int j=0;j<=min(amax-n,g);++j)row[j]+=c*Y[j];
                                c=c*(d-p-n)*a/(v*(n+1));
                            }
                            c0=-c0/v;
                        }
                    }
                    co=co*(r-2*g-h)/(h+1);
                }
                factor=factor*(r-2*g)*(r-2*g-1)*z*d*(d-1)/((g+1)*(r-g)*x*x);
            }
        }
        // L1 bounds including smoothing, truncation and rounding.
        D A=(L+1)/a;
        D fac[5]={1,A,A*A,(L+1)/w,(L+1)/V};
        for(int j=0;j<5;++j)e[j]=(lost[j]+big*fac[j]/power(10,L+1)+safety*all[j])*(1+scaleup)+tiny;
        bnorm=b.norm()*(1+scaleup);
        center=b.c();
        minval=b.lower()-e[0]-safety*bnorm;
        diag[9]=minval/center;
        for(D v:all)check(v<1e80L);
        check(center>1e-10L&&minval>1e-10L&&bnorm<1e80L);
        rel=e[0]/center;check(rel<1e-9L);
    }
    Approx ratio(int op,D a,D w)const{
        Poly<L+M> r;
        int x=op<3?op:0,y=op==3,z=op==4;
        for(int h=0;2*(h+z)+x+y<=L;++h){
            for(int i=0;i+2*(h+z)+x+y<=L;++i){
                D* row=r.line(h,i);
                const D* v=b.line(h+z,i+x);
                D k=op==1?(i+1)/a:op==2?(i+1)*(i+2)/(a*a):(h+1)/V;
                for(int j=0;i+j+2*(h+z)+x+y<=L;++j)row[j]=v[j+y]*(op==3?(j+1)/w:k);
            }
        }
        D n0=r.norm();
        Approx ans;
        for(int h=0;2*h<=M;++h)for(int i=0;i+2*h<=M;++i)
        for(int j=0;i+j+2*h<=M;++j){
            D c=ans.p.line(h,i)[j]=r.line(h,i)[j]/center;
            for(int l=0;2*l<=L;++l)for(int m=0;m+2*l<=L;++m){
                D* o=r.line(h+l,i+m)+j;const D* v=b.line(l,m);
                for(int n=0;n+m+2*l<=L;++n)o[n]-=c*v[n];
            }
        }
        D norm=ans.p.norm()*(1+scaleup);
        check(norm<1e12L&&n0<1e90L);
        ans.err=(r.norm()+e[op]+norm*e[0]+safety*(n0+bnorm*norm))*(1+scaleup)/minval+tiny;
        return ans;
    }
};
struct Box{D ld,ud,lc,uc,dv,uv,gu;};
Box one(int k,int dir,D x,D a,D z,D w){
    Poly<M> U,Y,Z;
    Poly<2*M> C;
    D errU=0,errC=0,errY=0,errZ=0;
    const int i=k+(dir==1),l=k+(dir==4),ep=dir<=2;
    D s=i+l,R=s*(s-1)/(s+1)/(s+2),er=safety;
    for(int j=-1;j<=1;++j){
        Row b(i+j,l+j,ep,x,a,z,w);
        if(!j)R/=b.center*b.center;
        else R*=b.center;
        int t=j==0?-2:1;
        er+=2*abs(t)*b.rel;
        auto f=b.ratio(1,a,w),g=b.ratio(2,a,w),h=b.ratio(3,a,w),p=b.ratio(4,a,w);
        D fm=f.top(),gm=g.top(),hm=h.top(),pm=p.top();
        errU+=abs(t)*(f.err+safety*fm);
        errC+=abs(t)*(g.err+2*fm*f.err+safety*(gm+fm*fm));
        errY+=abs(t)*(h.err+safety*hm);
        errZ+=abs(t)*(p.err+safety*pm);
        for(int a0=0;a0<Poly<M>::dim;++a0){
            U.a[a0]+=t*f.p.a[a0];Y.a[a0]+=t*h.p.a[a0];Z.a[a0]+=t*p.p.a[a0];
        }
        for(int m=0;2*m<=M;++m)for(int r=0;r+2*m<=M;++r)for(int s=0;s+r+2*m<=M;++s){
            C.line(m,r)[s]+=t*g.p.line(m,r)[s];
            D q=t*f.p.line(m,r)[s];
            for(int v=0;2*v<=M;++v)for(int y=0;y+2*v<=M;++y){
                D* e=C.line(v+m,y+r)+s;
                const D* b=f.p.line(v,y);
                for(int x=0;x+y+2*v<=M;++x)e[x]-=q*b[x];
            }
        }
    }
    D uu=(U.norm()+errU)*(1+scaleup)+tiny;
    D yy=(Y.norm()+errY)*(1+scaleup)+tiny;
    D zz=(Z.norm()+errZ)*(1+scaleup)+tiny;
    D ey=(Y.norm(1)+errY)*(1+scaleup)+tiny;
    D ec=(C.norm(1)+errC)*(1+scaleup)+tiny;
    D ez=(Z.norm(1)+errZ)*(1+scaleup)+tiny;
    D q=(uu*a+yy*w+zz*V+er)*(1+scaleup)+safety;
    check(q<.05L);
    D low=R*(1-q)*(k+1)*(1-scaleup),up=R/(1-q)*(k+1)*(1+scaleup);
    D ld=low*(Y.c()-ey),ud=up*(Y.c()+ey);
    D lc=k*k*low*(-C.c()-ec-uu*uu),uc=k*k*up*(-C.c()+ec);
    D dv=min(low*(-Z.c()-ez),up*(-Z.c()-ez)),uv=max(low*(-Z.c()+ez),up*(-Z.c()+ez));
    diag[0]=ld;diag[1]=ud;diag[2]=lc;diag[3]=uc;diag[4]=dv;diag[5]=uv;
    diag[6]=errU;diag[7]=errC;diag[8]=errZ;
#ifdef SINGLE_LOCAL
    diag[10]=(k+1)*(1-R);diag[11]=er;
    check(ld>.00025L&&ud<.0029L&&lc>35.1L&&uc<259.9L&&dv>1.L&&uv<22.9L);
#else
    check(ld>.001101L&&ud<.00249L&&lc>50.01L&&uc<199.9L&&dv>5.1L&&uv<15.9L);
#endif
    return {ld,ud,lc,uc,dv,uv,up*uu};
}
struct Info{
    long long count=0,num=0;
    Box b={1,0,1e10L,0,1e10L,-1e10L,0};
    void add(Box a){
        ++count;
        b={min(b.ld,a.ld),max(b.ud,a.ud),min(b.lc,a.lc),max(b.uc,a.uc),min(b.dv,a.dv),max(b.uv,a.uv),max(b.gu,a.gu)};
    }
} info;
void debug(int k,int m,D x,D a,D z,D w){
    cerr<<setprecision(15)<<"FAIL k m x a z w "<<k<<" "<<m<<" "<<x<<" "<<a<<" "<<z<<" "<<w<<endl;
    for(D t:diag)cerr<<t<<" ";
    cerr<<endl;exit(1);
}
void box(int k,int m,D x,D a,D z,D w,int depth=0){
    try{info.add(one(k,m,x,a,z,w));return;}catch(Split&){}
    if(depth>=6)debug(k,m,x,a,z,w);
    ++info.num;
    if(a*12>w*k*.0013L){
        box(k,m,x-a/2,a/2,z,w,depth+1);box(k,m,x+a/2,a/2,z,w,depth+1);
    }else{
        box(k,m,x,a,z-w/2,w/2,depth+1);box(k,m,x,a,z+w/2,w/2,depth+1);
    }
}
void run(int k){
    info={};
    int h0=3*k/4,h1=(31*k+31)/32;
    for(int m=1;m<=4;++m)for(int j=h0;j<h1;++j)
        box(k,m,D(2*j+1)/8,.125L,71.5625L,1.4375L);
    auto t=info.b;
    cout<<setprecision(10)<<"shape "<<k<<" "<<info.count<<" "<<info.num<<" "<<t.ld<<" "<<t.ud<<" "<<t.lc<<" "<<t.uc<<" "<<t.dv<<" "<<t.uv<<endl;
}
void probe(){
    int k;long long u,y,c,d;
    while(cin>>k>>u>>y>>c>>d){
        if(k==384)continue;
        D x=ldexp(round(ldexp(D(u)/100000000,32)),-32);
        D z=ldexp(round(ldexp(D(y)/1000000000,32)),-32)+1.L/128;
        D a=0x1p-17L,w=0x1p-6L;
        assert(abs(1e8L*x-u)<1&&abs(1e9L*(z-1.L/128)-y)<1);
        try{
            auto b=one(k,1,x,a,z,w);
            auto l=[](D x,D s){return (long long)floor(x*s)-1;};
            auto h=[](D x,D s){return (long long)ceil(x*s)+1;};
            cout<<"probe "<<k<<" "<<l(b.ld,1e10L)<<" "<<h(b.ud,1e10L)<<" "<<l(b.dv,1e6L)<<" "<<h(b.uv,1e6L)<<" "<<h(b.gu,1e11L)<<endl;
        }catch(Split&){debug(k,1,x,a,z,w);}
    }
}
}
#ifndef SINGLE_LOCAL
int main(int argc,char**argv){
    static_assert(numeric_limits<long double>::is_iec559 && numeric_limits<long double>::digits>=64 && numeric_limits<long double>::max_exponent>=16384);
    if(std::fegetround()!=FE_TONEAREST)return 2;
    local::init();
    if(argc==1){local::probe();return 0;}
    if(argc!=3)return 2;
    int a=atoi(argv[1]),b=atoi(argv[2]);
    if(a<114||a>b||b>383)return 2;
    for(int k=a;k<=b;k++)local::run(k);
}
#endif
