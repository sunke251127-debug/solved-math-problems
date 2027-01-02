// Finite rows by positive recurrences and one-sided interpolation on a geometric mesh.
// Strict IEEE arithmetic.  Description in 03-log-grid.md.
#include <algorithm>
#include <array>
#include <vector>
#include <iostream>
#include <iomanip>
#include <cfenv>
#include <limits>
#include <cmath>
#include <stdexcept>
#include <cassert>
#include <chrono>
#ifdef __FAST_MATH__
#error strict FP required
#endif
using namespace std;
using D=long double;
using LL=long long;
constexpr int M=6;
constexpr D E=3e-12L;
LL nstep=0,nfail=0,ntight=0,good[M+1]={};
D coeff[M+1],bin[M+1][2*M+1];
void init(){
    static_assert(numeric_limits<D>::digits>=64);
    static_assert(numeric_limits<D>::max_exponent>=16384);
    assert(fegetround()==FE_TONEAREST);
    volatile D u=1,h=0x1p-63L;
    assert(u+h!=u&&u-h!=u);
    coeff[0]=4;
    for(int j=1;j<=M;++j){
        coeff[j]=coeff[j-1]*(2*j-1)/(8*j);
        bin[j][0]=1;
        for(int a=1;a<=2*j;++a)bin[j][a]=-bin[j][a-1]*(2*j+1-a)/a;
    }
}
// A[n],B[n] each are mixtures of geometric sequences. Check A>B on [0,1].
bool cert(const D*A,const D*B){
    const D a=A[0],b=A[1];
    D x=a-B[0],y=b-B[1];
    if(!(x>E*a && y>E*b))return false;
    const D h=b/a,l=a/b;
    D u=1,v=1;
    D gap=x+l*y-8*E*a;
    D P[2*M+2],Q[2*M+2];
    D *p=P+M,*q=Q+M;
    p[0]=a;p[1]=b*l;q[0]=B[0];q[1]=B[1]*l;v=l;
    for(int j=1;j<=M;++j){
        u*=h;v*=l;
        p[-j]=A[-j]*u;q[-j]=B[-j]*u;
        p[j+1]=A[j+1]*v;q[j+1]=B[j+1]*v;
        D dl=0,dr=0,el=0,er=0;
        for(int t=-j;t<=j;++t){
            D c=bin[j][t+j];
            dl+=p[t]*c;dr+=p[t+1]*c;
            el+=q[t]*c;er+=q[t+1]*c;
        }
        D err=E*(p[-j]+p[j+1]+q[-j]+q[j+1])*(1<<(2*j));
        D f=coeff[j];
        if(j%2==0){
            swap(dl,el);swap(dr,er);
        }
        if(gap>f*(max(dl,dr)+err)){++good[j];return true;}
        gap-=f*max(D(0),max(dl-el,dr-er)+err);
        if(!(gap>0))return false;
    }
    return false;
}
struct Cell{D sum,last;};
struct Row {
    D D0,E0;
};
struct Ref{
    D c,d;bool use;
};
struct Quad{D a[4];};
struct Problem{
    int p,P,K,first,segs,sz,mink,too;
    D v,q,cap;
    vector<D> weight;
    vector<vector<Ref>> ref;
    vector<Cell> mem;
    vector<Row> pulse;
    vector<Quad> b[3];
    vector<D> d,e,l,cc;
    Problem(int p,int P,int K,int mink,int first,int segs,int denominator,D cap):
        p(p),P(P),K(K),first(first),segs(segs),sz(segs+1+2*M),mink(mink),too(p*(27*(K+1)/100+2)),v(1.L/p),q(1+1.L/denominator),cap(cap),
        weight(sz),ref(K+1,vector<Ref>(sz)),
        mem((K+2)*p*sz),pulse((K+2)*sz),
        d(p*sz),e(p*sz),l(p*sz),cc(p*sz){
        for(auto& w:b)w.resize(p*sz);
        assert(P>=8&&P<=p && p<=2624 && K>=mink&&K<=240 && mink>=1 && too<=350000);
        assert(sz<=1000&&denominator>=6);
        for(int t=0;t<sz;++t){
            int idx=first+t-M;D z=cap;
            for(int j=0;j<idx;++j)z/=q;
            for(int j=0;j>idx;--j)z*=q;
            weight[t]=z*v*v;
            assert(weight[t]>.1L &&weight[t]<4000);
            D a=1,b=P/sqrtl(z),y=b;
            int r=1;
            for(int k=1;k<=K;++k){
                int j=k+!(k%2);
                while(r<j){D x=a+y*b;a=b;b=x;++r;}
                D c=b*b;
                D f=(k+1.L)*(j+2);
                D h=((f-j-1)*c+(j+1.L)*(j+1))/f;
                ref[k][t]={c,h,h*(k+2)>(k+1)*c};
            }
        }
    }
    void verify(int k,int start){
        int nmax=min(start+p-1,p*(3*k+7)-1);
        D A[1001],B[1001],L[1001],R[1001];
        D const flat=(k+1.L)/(k+2);
        nmax=min(nmax,27*p*(k+1)/100);
        for(int n=max(max(2*k+1,start),16*p*k/100);n<=nmax;++n){
            int w=(n-start)*sz;
            Quad *x=b[(k-1)%3].data()+w,*y=b[k%3].data()+w,*h=b[(k+1)%3].data()+w;
            for(int dir=0;dir<4;++dir){
                int m=2*k+2+(dir==0)+(dir==3)-(dir<2);
                if(n<m||100*n<16*p*(k+(dir==0))||100*n>27*p*(k+(dir==0)))continue;
                for(int t=0;t<sz;++t){
                    D a=y[t].a[dir]*y[t].a[dir];
                    D b0=x[t].a[dir]*h[t].a[dir];
                    L[t]=flat*a;R[t]=b0;
                    A[t]=ref[k][t].d*a;
                    B[t]=ref[k][t].c*b0;
                    assert(A[t]>1e-4400L&&A[t]<1e4400L&&R[t]>1e-4620L&&R[t]<1e4400L);
                }
                for(int j=M;j<M+segs;++j){
                    ++nstep;
                    if(cert(L+j,R+j))continue;
                    if(ref[k][j].use && cert(A+j,B+j))continue;
                    if(++nfail<=20)cerr<<"bad "<<p<<" "<<dir+1<<" "<<k<<" "<<n<<" "<<j+first-M
                        <<" "<<weight[j]<<" "<<1-B[j]/A[j]<<" "<<1-B[j+1]/A[j+1]<<endl;
                    if(max(A[j]-B[j],L[j]-R[j])<=0 || max(A[j+1]-B[j+1],L[j+1]-R[j+1])<=0)++ntight;
                }
            }
        }
    }
    void run(){
        int n=p*sz;
        for(int start=0;start<too;start+=p){
            for(int a=0;a<p;++a)for(int t=0;t<sz;++t){
                l[t*p+a]=0;d[t*p+a]=1;e[t*p+a]=D(start+a)*v;
            }
            for(int i=0;i<=min(K+1,(start+p+1)/2);++i){
                Cell *A=mem.data()+i*n;
                Quad *W=b[i%3].data();
                // For each weight, consecutive blocks supply the suffix and prefix of a U convolution.
                int low=max(0,(16*p*(i-1))/100-start),high=min(p,27*p*(i+2)/100+1-start);
                if(i<mink-1)high=0;
                for(int t=0;t<sz;++t){
                    D sum=0,z=weight[t];
                    int u=t*p;
                    for(int y=u;y<u+p;++y){
                        D c=v*(sum+A[y].sum)+z*A[y].last;
                        A[y].last=l[y];
                        cc[y]=c;
                        sum+=d[y];
                    }
                    for(int a=low;a<high;++a){
                        int y=u+a;
                        W[a*sz+t]={cc[y]+v*d[y],d[y]+v*l[y],d[y],e[y]};
                    }
                    sum=0;
                    for(int y=u+p-1;y>=u;--y){
                        sum+=d[y];A[y].sum=sum;
                    }
                    auto &r=pulse[i*sz+t];
                    D aa=r.D0,bb=r.E0;
                    for(int y=u;y<u+p;++y){
                        l[y]=e[y];e[y]=bb;d[y]=aa;
                        bb+=aa*v;aa+=cc[y]*v;
                    }
                    r.D0=aa;r.E0=bb;
                }
                if(i>=mink+1)verify(i-1,start);
            }
        }
    }
};
int main(){
    init();
    int p,P,K,L,base,offset,end,batch;
    D high;
    while(cin>>p>>P>>L>>K>>base>>high>>offset>>end>>batch){
        auto then=chrono::steady_clock::now();
        nstep=nfail=ntight=0;
        for(auto& x:good)x=0;
        for(int j=offset;j<end;j+=batch){
            Problem u(p,P,K,L,j,min(batch,end-j),base,high);
            u.run();
        }
        cout<<"p "<<p<<" k "<<L<<" "<<K<<" idx "<<offset<<" "<<end<<" trials "<<nstep<<" bad "<<nfail<<" tight "<<ntight<<" success";
        for(int i=1;i<=M;++i)cout<<" "<<good[i];
        cout<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-then).count()<<endl;
    }
}
