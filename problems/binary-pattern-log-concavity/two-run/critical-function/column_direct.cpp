// Positive recurrence in n and number of additional hits; no cancellation.
#include <cmath>
#include <vector>
#include <array>
#include <limits>
#include <iostream>
#include <cstdlib>
#include <cfenv>
#include <stdexcept>
#include <algorithm>
#ifdef __FAST_MATH__
#error Requires strict arithmetic
#endif
using std::vector;using std::min;using std::max;
using D=long double;
constexpr int MAXK=47,DEG=27;
using Row=std::array<D,DEG>;
using Vec=vector<Row>;
long long tested=0;
void check(bool v){if(!v)throw std::logic_error("check failed");}
constexpr D slack=1e-8L;
bool checkrow(const Row& l,const Row& c,const Row& h,int i,int s){
    int a=(i-1)/2,b=i/2,d=(i+1)/2;
    D x[DEG]={},y[DEG]={};
    for(int j=0;j<=b;++j)x[j]=c[j]+(j?x[j-1]:0.L);
    for(int j=0;j<=d;++j)y[j]=h[j]+(j?y[j-1]:0.L);
    for(int q=0;q<=i;++q){
        D p=0,n=0;
        for(int j=0;j<=min(q,b);++j)p+=c[j]*x[min(b,q-j)];
        for(int j=0;j<=min(q,a);++j)n+=l[j]*y[min(d,q-j)];
        if(!(s*1999*p>(s+1)*2000*n*(1+slack)))return false;
    }
    return true;
}
void dir(int p,int t){
    const int ep=t<=2,delta=t==1,ds=t==4,m=1+ds-delta;
    const int lim=MAXK+delta+1;
    const int n=p*(5*lim+9)/2+3;
    Vec X(n+1),Y(n+1),Z(n+1);
    for(int i=0;i<=n;++i)Y[i][0]=m==0?(i==0):m==1?(i>=1):max(i-1,0);
    vector<D> left(n+1),right(n+1);
    const D z=(D(157)*p*p)/100;
    for(int i=1;i<=lim;++i){
        for(int j=0;j<=i/2;++j){
            for(int a=0;a<=n;a+=p){
                int h=min(a+p,n+1);D x=0,y=0;
                for(int b=a;b<h;++b)left[b]=(x+=Y[b][j]);
                for(int b=h-1;b>=a;--b)right[b]=(y+=Y[b][j]);
            }
            D q=0,b=0;
            for(int a=0;a<=n;++a){
                if(a>=2){
                    int r=a-2;
                    q+=left[r];
                    if(r-p+1>=0 && r%p!=p-1)q+=right[r-p+1];
                }
                if(i==1 && ep && a>=1)q+=Y[a-1][j];
                if(j && a>=p+2)b+=z*X[a-p-2][j-1];
                q+=b;
                Z[a][j]=q;
            }
        }
        int k=i-delta-1;
        if(k>=11){
            int first=2*k+delta+ds-ep+3;
            int last=p*(5*(k+delta)+8)/2+1;
            check(last<=n);
            for(int a=first;a<=last;++a){
                ++tested;
                if(!checkrow(X[a],Y[a],Z[a],i-1,k+ds)){
                    std::cerr<<"failed p dir k N "<<p<<" "<<t<<" "<<k<<" "<<a-1<<"\n";
                    std::exit(1);
                }
            }
        }
        X.swap(Y);Y.swap(Z);
    }
}
int main(int argc,char**argv){
    static_assert(std::numeric_limits<D>::digits>=64 && std::numeric_limits<D>::max_exponent>=16384);
    check(std::fegetround()==FE_TONEAREST);
    int a=argc>=2?std::atoi(argv[1]):24,b=argc>=3?std::atoi(argv[2]):a;
    for(int p=a;p<=b;++p){
        tested=0;
        for(int i=1;i<=4;++i)dir(p,i);
        std::cout<<"p "<<p<<" centers "<<tested<<std::endl;
    }
}
