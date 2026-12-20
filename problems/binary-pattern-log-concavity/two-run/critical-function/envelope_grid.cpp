// Standard C++17. Integer and dyadic inputs. See 03-grid.md for proof.
#include <algorithm>
#include <array>
#include <iostream>
#include <iomanip>
#include <map>
#include <vector>
#include <cfenv>
#include <limits>
#include <cstdlib>
#include <cmath>
#include <stdexcept>
#include <ctime>
#ifdef __FAST_MATH__
#error require strict IEEE operations
#endif
using std::max; using std::min; using std::vector;
using D=long double;
using LL=long long;
constexpr int LIMIT=241;
constexpr int MAXU=3*LIMIT+10;
// All length and activity endpoints are multiples of 2^-22.
constexpr LL S=1LL<<22;
constexpr LL TOP=294172345; // checked at startup; covers 70.1361524
constexpr LL Z0=70*S+139*S/1024;
constexpr LL U0=24*S+37*S/128,U1=24*S+38*S/128;
D bin[2*MAXU+2][LIMIT+4];
long long neval=0,nrow=0,nleaf=0;
int k,r,s,d,j;
struct Eval{
    D R,mu,b[3];
};
struct Row{
    LL u;
    int m[3];
    D c[3][2][LIMIT/2+3]{};
    Row(LL a):u(a){
        ++nrow;
        const int q=u/S;
        D t=D(u%S)/S;
        D b[2*LIMIT+8]={};
        b[0]=1;
        // At this stage b[h] is the density B_(n+1)(h+t).
        for(int n=0;n<=r+s+2;++n){
            if(n){
                D inv=1/D(n);
                for(int h=min(n,q);h>0;--h)
                    b[h]=((h+t)*b[h]+(n+1-h-t)*b[h-1])*inv;
                b[0]=(b[0]*t)*inv;
            }
            for(int a=0;a<=2;++a){
                int i=r-1+a,l=s-1+a;
                int b0=i+l-n;
                if(b0<0)continue;
                int der=b0%2,g=b0/2;
                if(g>i/2||g>q||l<der)continue;
                D v=0;
                for(int h=0;h<=min(n,q-g);++h)
                    v+=b[h]*bin[q-g-h+l-der][l-der];
                c[a][der][g]=bin[i-g][g]*v;
            }
        }
        for(int a=0;a<3;++a)m[a]=min((r+a-1)/2,q);
    }
    Eval at(LL Z)const{
        ++neval;
        D z=D(Z)/S;
        D f[3]={},g[3]={},v=0;
        for(int a=0;a<3;++a){
            for(int i=m[a];i>=0;--i){
                f[a]=f[a]*z+c[a][0][i];
                g[a]=g[a]*z+c[a][1][i];
            }
        }
        for(int i=m[1];i>=1;--i)v=v*z+i*c[1][0][i];
        v*=z;
        D ratio=(f[0]/f[1])*(f[2]/f[1]);
        if(!(ratio>0 && ratio<1e6L))throw std::logic_error("row range");
        return {ratio,v/f[1],{g[0]/f[0],g[1]/f[1],g[2]/f[2]}};
    }
};
D allow(LL Z){
    D z=D(Z)/S;
    // E_i = z^i / A_i^2, via the successive ratios z^(1/2) A_(i-1)/A_i
    D a=1,b=1,t=z;
    for(int i=2;i<=j;++i){
        D x=b+z*a;
        a=b;b=x;t*=z;
    }
    D q=D(k+1)/(k+2);
    return max(q,1-D(j+1)/(j+2)/(k+1)*(1-(j+1)*t/(b*b)));
}
struct Pair{
    Eval u,v;
    D A,e,R;
};
constexpr D PAD=2e-12L;
Pair column(const Row& u,const Row& v,LL z){
    Eval a=u.at(z),b=v.at(z);
    D h=D(v.u-u.u)/S;
    D e=0;
    for(int j=0;j<3;++j){
        int l=s+j-1;
        if(l==0)continue;  // F_{0,0} or F_{1,0} constant for u>=1
        D B=b.b[j]*(1+PAD);
        D w=h*B/l;
        if(!(w<.75L)){e=2;break;}
        if(j==1){
            D A=a.b[j];
            D t=h*(B-A*(1-PAD))+h*h*max(A*A*(1+PAD),B*B/(1-w))/(2*l);
            e+=max(D(0),t)/2;
        }else{
            D x=h*B/(1-w);
            e+=x*x/(8*l);
        }
    }
    return {a,b,allow(z)*(1-PAD),e*(1+PAD)+PAD,max(a.R,b.R)*(1+PAD)};
}
using Range=std::pair<LL,LL>;
bool excluded(LL u,LL v,LL a,LL b){
    return k==114 && d==-1 && u>=U0 && v<=U1 && a>=Z0;
}
void solve(const Row& u,const Row& v,const vector<Range>& left){
    vector<Range> children;
    auto add=[&](LL a,LL b){
        if(!children.empty() && children.back().second==a)children.back().second=b;
        else children.push_back({a,b});
    };
    auto step=[&](auto&& self,LL a,LL b,const Pair& A,const Pair& B)->void{
        if(excluded(u.u,v.u,a,b))return;
        D dz=D(b-a)/a;
        D delta=max(D(0),B.v.mu*(1+PAD)-A.u.mu*(1-PAD));
        D e=max(A.e,B.e)+dz*delta*(.5L+PAD)+PAD;
        D q=max(A.R,B.R);
        if(e<.9L && q<A.A*(1-e)*(1-PAD)){
            ++nleaf;
            return;
        }
        // Safe to change the split rule without changing the certificate.
        if((A.R>A.A*(1-A.e*1.75L)||B.R>B.A*(1-B.e*1.75L)||
            max(A.e,B.e)>dz*delta*.90L+(B.A-A.A)/A.A) && v.u-u.u>1){
            add(a,b);return;
        }
        if(b-a<=1){
            if(v.u-u.u>1){add(a,b);return;}
            std::cerr<<std::setprecision(18)<<"inconclusive k,d,u,z,gap,e "<<k<<" "<<d<<" "<<D(u.u)/S<<" "<<D(a)/S<<" "<<A.A-q<<" "<<e<<"\n";
            std::exit(1);
        }
        LL m=(a+b)/2;
        auto M=column(u,v,m);
        self(self,a,m,A,M);
        self(self,m,b,M,B);
    };
    for(auto h:left)step(step,h.first,h.second,column(u,v,h.first),column(u,v,h.second));
    if(!children.empty()){
        LL m=(u.u+v.u)/2;
        Row w(m);
        solve(u,w,children);solve(w,v,children);
    }
}
void run(int kval,int dir){
    k=kval;d=dir;
    r=k+(d==-1);s=r+d;j=k+!(k%2);
    LL end=(5*r+8)*S/2;
    LL a=S;
    while(a<end){
        LL b=min(a*2,end);
        if(k==114 && d==-1){
            if(a<U0)b=min(b,U0);
            else if(a<U1)b=min(b,U1);
        }
        LL top=(k==114&&d==-1&&a>=U0&&b<=U1)?Z0:TOP;
        Row u(a),v(b);
        solve(u,v,{{S,top}});
        a=b;
    }
}
#ifndef FRONTIER_EMBED
int main(int argc,char**argv){
    static_assert(std::numeric_limits<D>::is_iec559 && std::numeric_limits<D>::digits>=64 && std::numeric_limits<D>::max_exponent>=16384,"80-bit extended precision or better");
    if(std::fegetround()!=FE_TONEAREST || TOP*10000000LL<S*701361524LL)return 2;
    volatile D one=1,small=0x1p-63L;
    if((one+small)-one!=small)return 3;
    for(int i=0;i<=2*MAXU;++i){
        bin[i][0]=1;
        for(int j=1;j<=min(i,LIMIT+3);++j)
            bin[i][j]=bin[i-1][j-1]+bin[i-1][j];
    }
    int a=argc>=2?std::atoi(argv[1]):1;
    int b=argc>=3?std::atoi(argv[2]):a;
    if(a<1 || a>b || b>LIMIT-2)return 2;
    for(int i=a;i<=b;++i){
        neval=nleaf=nrow=0;
        std::clock_t start=std::clock();
        for(int t=-1;t<=1;++t)if(argc<=3 || t==std::atoi(argv[3]))run(i,t);
        std::cout<<"k "<<i<<" rows "<<nrow<<" eval "<<neval<<" leaves "<<nleaf<<" sec "<<double(std::clock()-start)/CLOCKS_PER_SEC<<std::endl;
    }
}
#endif
