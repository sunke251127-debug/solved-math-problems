// Uniform shape on the limiting contact bands. Strict x87 or wider arithmetic.
// See 03-frontier-grid.md for the comparison and accumulated error bounds.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cfenv>
#include <limits>
#include <iostream>
#include <iomanip>
#include <cstdlib>
#include <stdexcept>
using namespace std;
#ifdef __FAST_MATH__
#error Strict evaluation needed
#endif
namespace localband{
using D=long double;
constexpr int L=26,M=7;
constexpr D safety=0.00000000000001L;  // greater than 100000 elementary errors
constexpr D safety2=0.0000000000001L;
constexpr D tiny=0x1p-80L;
D power(D x,int n){
    D a=1;
    for(;n>0;n>>=1,x=x*x)if(n&1)a*=x;
    return a;
}
struct Split{};
void check(bool t){if(!t)throw Split{};}
template<int n>struct Poly{
    D a[n+1][n+1]={};
    D norm()const{
        D t=0;
        for(int i=0;i<=n;++i)for(int j=0;j<=n-i;++j)t+=abs(a[i][j]);
        return t;
    }
    D rad()const{
        D t=0;
        for(int i=0;i<=n;++i)for(int j=0;j<=n-i;++j)if(i+j)t+=abs(a[i][j]);
        return t;
    }
    D c()const{return a[0][0];}
    D lower()const{
        D t=0;
        for(int i=0;i<=n;++i)for(int j=0;j<=n-i;++j)t+=((i+j)&1)?-a[i][j]:a[i][j];
        return t;
    }
};
struct Approx{
    Poly<M> q;
    D err;
    D top()const{return (1+safety2)*(q.norm()+err)+tiny;}
};
struct Row{
    Poly<L> b;
    D e[4]={},u0[4]={},center,rel,minval,bnorm;
    Row(int i,int l,D x,D a,D z,D w){
        // (u,Y)=(x+a*X,z+w*Z).  Scale by x^(i+l)/(i+l)! .
        assert(i>=113&&l>=113&&i<=385&&l<=385&&x>20&&x<94&&
            a>=0x1p-16L&&a<=.125L&&w>=0x1p-14L&&w<=1.375L);
        check(int(x-a)==int(x));
        check(x+a<=int(x)+1);
        D factor=1;
        D big=0,lost[4]={};
        const int s=i+l;
        for(int g=0;g<=min(i/2,int(x));g++){
            D Y[L+1]={1};
            for(int j=1;j<=min(g,L);++j)Y[j]=Y[j-1]*(g-j+1)*w/(z*j);
            const int d=s-2*g;
            D co=factor;
            for(int h=0;h<=min(i-2*g,int(x)-g);h++){
                D v=x-g-h;
                D c=co*power(v/x,d);
                D q=power(1+w/z,g);
                D total=co*power((v+a)/x,d)*q;
                big+=co*power((v+10*a)/x,d)*power(1+10*w/z,g);
                D A=d/(v+a);
                const D mass[4]={total,total*A,total*A*A,total*g/z};
                for(int j=0;j<4;++j)u0[j]+=mass[j];
                if(total<0x1p-75L){
                    for(int j=0;j<4;++j)lost[j]+=mass[j];
                }else{
                    if(h&1)c=-c;
                    for(int n=0;n<=L;n++){
                        for(int j=0;j<=min(L-n,g);j++)b.a[n][j]+=c*Y[j];
                        c=c*(d-n)*a/(v*(n+1));
                    }
                }
                co=co*(i-2*g-h)/(h+1);
            }
            factor=factor*(i-2*g)*(i-2*g-1)*z*d*(d-1)/((g+1)*(i-g)*x*x);
        }
        // Total degrees above L, before and after taking the three derivatives.
        D A=(L+1)/a;
        const D fac[4]={1,A,A*A,(L+1)/w};
        for(int j=0;j<4;j++)
            e[j]=(lost[j]+fac[j]*big/power(10,L+1)+safety*u0[j])*(1+safety2)+tiny;
        bnorm=b.norm()*(1+safety2);
        center=b.c();
        minval=b.lower()-e[0]-safety*bnorm;
        check(center>1e-10L&&minval>1e-10L&&bnorm<1e80L);
        for(D f:u0)check(f<1e80L);
        rel=e[0]/center;
        check(rel<1e-9L);
    }
    Approx ratio(int op,D a,D w)const{
        // op = 1 u, 2 uu, 3 Y
        Poly<L+M> r;
        int v=op==3?0:op,h=op==3;
        for(int i=0;i<=L-v-h;++i)for(int j=0;j<=L-v-h-i;j++){
            D t=op==1?(i+1)/a:op==2?(i+1)*(i+2)/(a*a):(j+1)/w;
            r.a[i][j]=b.a[i+v][j+h]*t;
        }
        D n0=r.norm();
        Approx ans;
        for(int i=0;i<=M;++i)for(int j=0;j<=M-i;++j){
            D t=ans.q.a[i][j]=r.a[i][j]/center;
            for(int k=0;k<=L;++k)for(int l=0;l<=L-k;++l)
                r.a[i+k][j+l]-=t*b.a[k][l];
        }
        D norm=ans.q.norm()*(1+safety2);
        check(norm<1e12L&&n0<1e90L);
        ans.err=(r.norm()+e[op]+norm*e[0]+safety*(n0+bnorm*norm))*(1+safety2)/minval+tiny;
        return ans;
    }
};
struct Info{
    D minD=1,maxD=0,minC=1e9L,maxC=0;
    long long count=0,sub=0;
    void add(D a,D b,D c,D d){
        minD=min(minD,a);maxD=max(maxD,b);minC=min(minC,c);maxC=max(maxC,d);++count;
    }
};
Info info;
D diag[10];
void one(int k,int m,D x,D a,D z,D w){
    // L=log of adjacent product ratio. Work with L_u,L_uu,L_Y.
    Poly<M> U,Y;
    Poly<2*M> C;
    D errU=0,errC=0,errY=0;
    const int i=k+(m==0),l=k+(m==2);
    const D s=i+l;
    D R=s*(s-1)/(s+1)/(s+2);
    D er=safety;
    for(int j=-1;j<=1;++j){
        Row b(i+j,l+j,x,a,z,w);
        if(j==0)R/=b.center*b.center;
        else R*=b.center;
        const int t=j==0?-2:1;
        er+=2*abs(t)*b.rel;
        auto f=b.ratio(1,a,w),g=b.ratio(2,a,w),h=b.ratio(3,a,w);
        D fm=f.top(),gm=g.top(),hm=h.top();
        errU+=abs(t)*(f.err+safety*fm);
        errC+=abs(t)*(g.err+2*fm*f.err+safety*(gm+fm*fm));
        errY+=abs(t)*(h.err+safety*hm);
        for(int r=0;r<=M;++r)for(int s=0;s<=M-r;++s){
            D p=f.q.a[r][s];
            U.a[r][s]+=t*p;
            Y.a[r][s]+=t*h.q.a[r][s];
            C.a[r][s]+=t*g.q.a[r][s];
            for(int v=0;v<=M;++v)for(int h=0;h<=M-v;++h)
                C.a[r+v][s+h]-=t*p*f.q.a[v][h];
        }
    }
    D uu=(U.norm()+errU)*(1+safety2)+tiny;
    D yy=(Y.norm()+errY)*(1+safety2)+tiny;
    D ev=(Y.rad()+errY)*(1+safety2)+tiny;
    D ec=(C.rad()+errC)*(1+safety2)+tiny;
    D q=(uu*a+yy*w+er)*(1+safety2)+safety;
    check(q<.05L);
    // 1-q <= exp(-q) and exp(q) <= 1/(1-q)
    D low=R*(1-q)*(k+1)*(1-safety2),up=R/(1-q)*(k+1)*(1+safety2);
    D ld=low*(Y.c()-ev),ud=up*(Y.c()+ev);
    D lc=k*k*low*(-C.c()-ec-uu*uu),uc=k*k*up*(-C.c()+ec);
    diag[0]=ld;diag[1]=ud;diag[2]=lc;diag[3]=uc;
    diag[4]=errU;diag[5]=errC;diag[6]=errY;diag[7]=q;
    check(ld>.001101L&&ud<.00249L&&lc>50.01L&&uc<199.9L);
    info.add(ld,ud,lc,uc);
}
void box(int k,int m,D x,D a,D z,D w,int depth=0){
    try{one(k,m,x,a,z,w);return;}catch(Split&){}
    if(depth>=12){
        cerr<<setprecision(15)<<"FAIL k m x a z w "<<k<<" "<<m<<" "<<x<<" "<<a<<" "<<z<<" "<<w<<endl;
        for(D t:diag)cerr<<t<<" ";
        cerr<<endl;exit(1);
    }
    ++info.sub;
    if(a*12>w*k*.0013L){
        box(k,m,x-a/2,a/2,z,w,depth+1);box(k,m,x+a/2,a/2,z,w,depth+1);
    }else{
        box(k,m,x,a,z-w/2,w/2,depth+1);box(k,m,x,a,z+w/2,w/2,depth+1);
    }
}
void verify(int k){
    info={};
    int h0=3*k/4,h1=(31*k+31)/32;
    for(int m=0;m<3;++m)for(int j=h0;j<h1;++j)
        box(k,m,D(2*j+1)/8,.125L,71.5L,1.375L);
    cout<<setprecision(10)<<"shape "<<k<<" "<<info.count<<" "<<info.sub<<" "<<info.minD<<" "<<info.maxD<<" "<<info.minC<<" "<<info.maxC<<endl;
}
}
int main(int argc,char**argv){
    static_assert(std::numeric_limits<long double>::is_iec559&&std::numeric_limits<long double>::digits>=64&&std::numeric_limits<long double>::max_exponent>=16384);
    if(std::fegetround()!=FE_TONEAREST||argc!=3)return 2;
    int a=atoi(argv[1]),b=atoi(argv[2]);
    if(a<114||a>b||b>383)return 2;
    for(int k=a;k<=b;++k)localband::verify(k);
}
