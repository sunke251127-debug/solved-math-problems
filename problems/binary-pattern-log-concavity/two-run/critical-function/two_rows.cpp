#include <algorithm>
#include <cmath>
#include <limits>
#include <iostream>
#include <iomanip>
#include <cstdlib>
#include <cassert>
#include <cfenv>
#include <vector>
#include <map>
#include <ctime>
#include <fstream>
#include <array>
#ifdef __FAST_MATH__
#error Need standard rounding
#endif
using namespace std;
using B=long double;
using F=double;
constexpr int top=191, cap=2*top+24;
constexpr B slack=2.e-11L;
using List=std::vector<B>;
using DB=std::vector<F>;
B choose[cap][cap];
static int p,k0,k1,M,span;
static long long count0,passedQ,passedO,passedW,passedM,checkedS;
static long long allChecks,farCount,subCount;
static B roots[55][cap];
int skips[cap];
static map<int,List> grids;
static void fail(int k,int d,int n,int j){
    cerr<<"unresolved p k direction N-or-degree j "<<p<<" "<<k<<" "<<d<<" "<<n<<" "<<j<<endl;
    exit(2);
}
List& C2(int P,int j){
    auto &v=grids[P*1000+j];
    if(!v.empty()) return v;
    B c[cap];
    v.assign(j,0);
    for(int i=0;i<=j/2;++i){
        c[i]=choose[j-i][i];
        for(int a=1;a<=j-2*i;++a)c[i]*=B(P)/p;
    }
    for(int i=0;i<=j/2;++i)for(int a=0;a<=j/2;++a)v[i+a]+=c[i]*c[a];
    return v;
}
using V=std::array<B,cap>;
static inline B br(B a,B b){return (1-slack)*a-(1+slack)*b;}
struct Pol {
    int n,h;
    DB v;
    Pol(int w,int s):n(w+1),h(s+1),v(n*h){}
    F* operator[](int a){return &v[a*h];}
};
// Coefficients of the polynomial tail, with y=(N-N0)/(pr), lambda=z/p^2.
struct Input {
   int k,d,r,s,ep,N,L;
   vector<List> H;
   vector<List> bn;
   Input(int K,int D):k(K),d(D),r(K+(D==3)),s(K+(D==0)),ep(D>=2),
       N(p*(r+1)+s+1), L(p*r),H(r+2,List(s+2)),bn(s+2,List(s+2)){
       // single-cell average ((1+w)^p-1)/(pw)
       H[0][0]=1;
       for(int q=1;q<=r+1;++q)
        for(int i=0;i<=s+1;++i)for(int a=0;a<=min(i,p-1);++a)
           H[q][i]+=H[q-1][i-a]*choose[p][a+1]/p;
       int S=s+1;
       bn[0][0]=1;
       for(int j=1;j<=S;++j){
           for(int i=0;i<=j;++i){
               bn[j][i]=bn[j-1][i]*(S-j+1)/j;
               if(i)bn[j][i]+=bn[j-1][i-1]*L/j;
           }
       }
   }
   Pol make(int off){
      int m=r+off,l=s+off;
      Pol A(m/2,l);
      B factor=1;
      for(int a=1;a<=l;a++)factor=factor*a/L;
      for(int h=0;2*h<=m;h++){
          V tmp={};
          for(int e=0;e<=ep && m-e>=2*h;e++){
             int q=m-e-2*h,a=p*(r+1-m+e+h);
             V ca={},z={};
             ca[0]=1;
             for(int i=1;i<=min(a,l);++i)ca[i]=ca[i-1]*(a-i+1)/i;
             for(int i=0;i<=l;i++)for(int b=0;b<=min(a,i);++b)z[i]+=ca[b]*H[q][i-b];
             B u=choose[m-e-h][h]*factor/(e?p:1);
             for(int j=0;j<=l;++j){
                 B w=z[l-j]*u;
                 for(int i=0;i<=j;++i)tmp[i]+=w*bn[j][i];
             }
          }
          for(int i=0;i<=l;i++){
              A[h][i]=F(tmp[i]);
              assert(0x1p-460<=A[h][i] && A[h][i]<0x1p460);
          }
      }
      return A;
   }
};
static void add(F* __restrict__ out,const F* __restrict__ a,const F* __restrict__ b,int n,int h,F c){
    for(int i=0;i<n;++i){
        F d=a[i]*c;
        for(int j=0;j<h;++j)out[i+j]+=d*b[j];
    }
}
static Pol mul(Pol &a,Pol &b){
    Pol z(a.n+b.n-2,a.h+b.h-2);
    for(int h=0;h<a.n;h++)for(int l=0;l<b.n;l++){
        if(&a==&b && h>l)continue;
        add(z[h+l],a[h],b[l],a.h,b.h,(&a==&b&&h!=l)?2:1);
    }
    return z;
}
// Arrays of exact counting polynomials up to rounding, before rescaling z.
struct Row {
    int stride; List v;
    Row(int l,int h):stride(h),v((l+1)*h) {}
    B *operator[](int n){return &v[stride*n];}
};
static int terms(const B *x,int d){while(d>=0 && !x[d])--d;return d+1;}
static int prod(B *y,const B *x,const B *z,int u,int v){
    if(u==0||v==0)return 0;
    fill(y,y+u+v-1,B(0));
    for(int i=0;i<u;i++)for(int j=0;j<v;j++)y[i+j]+=x[i]*z[j];
    return u+v-1;
}
// Both f and g are scaled to the variable lambda=z/p^2.
// In a length coefficient their common normalization absorbs s/(s+1).
struct Ratio {
    int k,n,d,w,s;
    V f,g,pos,neg;
    Ratio(Input& z,int l,Pol &a,Pol& b):k(z.k),n(l),d(z.d),w(max(a.n,b.n)),s(z.s){
        for(int i=0;i<w;++i){
            f[i]=i<a.n?B(a[i][n])*(s+1):0;
            g[i]=i<b.n?B(b[i][n])*s:0;
        }
    }
    Ratio(int r,int dir,int N,Row *t0,Row *t1,Row *t2):
          k(r-1-(dir==3)),n(N),d(dir),s(k+(!d)){
        B *a=(*t0)[N], *b=(*t1)[N], *c=(*t2)[N];
        int l=terms(a,(r-2)/2),h=terms(b,(r-1)/2),u=terms(c,r/2);
        assert(h&&l&&u);
        int y=prod(f.data(),b,b,h,h),z=prod(g.data(),a,c,l,u);
        w=max(y,z);fill(f.data()+y,f.data()+w,0);fill(g.data()+z,g.data()+w,0);
        B v=1;
        for(int i=0;i<w;++i){f[i]*=v;g[i]*=v;v*=p*p;}
    }
    bool qpass()const{
        for(int i=0;i<w;i++)
            if(br((k+1)*f[i],(k+2)*g[i])<0)return false;
        return true;
    }
    void split(int P,int j){
        int m=j+1,D=(k+1)*(m+1);
        int h=w+j;
        auto &u=C2(P,j);
        fill(pos.begin(),pos.begin()+h,B(0));
        fill(neg.begin(),neg.begin()+h,B(0));
        for(int i=0;i<w;++i){
            B a=(D-m)*f[i],b=D*g[i];
            pos[i+j]+=B(m*m)*f[i];
            for(int j0=0;j0<j;++j0){
                pos[i+j0]+=a*u[j0];
                neg[i+j0]+=b*u[j0];
            }
        }
    }
    // With ell>=0 check (ell - x d/dx) F instead of F.
    bool up(int j,B x,int ell=-1)const{
        B debt=0;
        for(int i=w+j-1;i>=0;--i){
            int d=ell<0?1:ell-i;
            B a=(d>=0?pos[i]:neg[i])*abs(d);
            B b=(d>=0?neg[i]:pos[i])*abs(d);
            B h=br(a,b+debt);
            if(i==0)return h>0;
            if(h<0){
                if(!x)return false;
                debt=(-h)*x*(1+slack);
            }else debt=0;
        }
        abort();
    }
    bool smooth(int j)const{
        // Test after multiplication by (1+lambda/384)^128.
        std::array<B,cap+128> a={},b={};
        int m=w+j;
        for(int i=0;i<m;i++){a[i]=pos[i];b[i]=neg[i];}
        for(int m0=m;m0<m+128;++m0)for(int i=m0;i>0;--i){
            a[i]+=a[i-1]/384;
            b[i]+=b[i-1]/384;
        }
        for(int i=0;i<m+128;i++)if(br(a[i],b[i])<0)return false;
        return br(a[0],b[0])>0;
    }
    void plain(bool tail){
        ++count0;
        if(qpass()){++passedQ;return;}
        int j=k+1-k%2;
        int P=p;
        if(p<=7) P=min(p,k<20?3:k<28?4:7);
        split(P,j);
        if(up(j,0)){++passedO;return;}
        if(p>=53 && smooth(j)){++passedO;++farCount;return;}
        bool top1=tail && d==0 && k==j && n==2*s-1 && P==p;
        if(!top1 && !up(j,roots[P][j]))fail(k,d,n,j);
        ++passedW;
        if(p<=7)return;
        split(p-1,j);
        if(!up(j,0))fail(k,d,n,-j);
        ++passedM;
        int j0=skips[j];
        if(j0>=1){
            split(p,j0);
            if(!up(j0,0))fail(k,d,n,-j0);
            ++subCount;
        }
    }
};
static void two(vector<Ratio>& rows,bool tail){
    auto &v=rows.front();
    int k=v.k,J=k+1-k%2,d=v.d;
    int extra=tail?1:0;
    int limit=int(rows.size())-extra;
    count0+=limit;
    bool allQ=true;
    for(int a=0;a<limit;a++)if(!rows[a].qpass()){allQ=false;break;}
    if(allQ){passedQ+=limit;return;}
    passedO+=limit;
    for(int j=J;j>=23;j-=2){
        // At j=k in IV the coefficient of highest degree in N is zero.
        bool zero=tail&&d==0&&j==k;
        int n=limit+extra-int(zero);
        B X=roots[2][j];
        bool ok=true;
        for(int i=0;i<n;++i){
            rows[i].split(2,j);
            if(!(zero&&i==n-1) && !rows[i].up(j,X))ok=false;
        }
        ++allChecks;
        if(ok)return;
        if(j<59)fail(k,d,v.n,j);
        for(int i=0;i<n;++i)
            if(!rows[i].up(j,X/2))fail(k,d,rows[i].n,j);
        bool dir=false;
        for(int ell=k+j-1;ell>=k+j-10;--ell){
            dir=true;
            for(int i=0;i<n;++i)
                if(!rows[i].up(j,X,ell)){dir=false;break;}
            if(dir)break;
        }
        if(!dir)fail(k,d,v.n,-j);
        ++checkedS;
    }
}
static int maxN(int k,int d){
    int r=k+(d==3),s=k+(d==0);
    return p>=25&&k>=34?(p*r-1)/2:p*(r+1)+s;
}
static bool omit(int k){
    return (p>=15 && k<=33 && k+1-k%2<=p);
}
// X_h(N) is the coefficient with the tiling count left out.
static void gen(int r,int h,int R,List &X,List &Y,Row **out){
    static List aux,C,A,B1;
    aux.resize(M+1);C.resize(M+1);A.resize(M+1);B1.resize(M+1);
    B ch=choose[r-h][h],prev=choose[r-h-1][h];
    int end=R;
    if(r==2*h){
        fill(C.begin(),C.end(),0);
        int s=r-1;
        if(p*h+s<=end){
            C[p*h+s]=1;
            for(int i=p*h+s+1;i<=end;i++)
                C[i]=C[i-1]*(i-p*h)/(i-p*h-s);
        }
    }else{
        // Blocked positive p-term sums.
        for(int b=0;b<=end;b+=p){
            B agg=0;
            for(int a=b-1;a>=max(0,b-p);a--)aux[a]=agg+=X[a];
            agg=0;
            for(int a=b;a<=min(end,b+p-1);a++){
                C[a]=agg+(b?aux[a-p]:0);
                agg+=X[a];
            }
        }
    }
    B l=0,z=0;
    for(int i=0;i<=end;i++){
        A[i]=l;B1[i]=z;z+=l;l+=C[i];
        (*out[0])[i][h]=B1[i]*ch;
        (*out[1])[i][h]=A[i]*ch;
        (*out[2])[i][h]=A[i]*ch+Y[i]*prev;
        (*out[3])[i][h]=C[i]*ch+X[i]*prev;
    }
    X.swap(A);Y.swap(B1);
}
void run(int P,int lo,int hi){
    p=P;k0=lo;k1=hi;
    M=0;
    for(int k=lo;k<=hi;++k)for(int d=0;d<4;++d)
        if(!omit(k))M=max(M,maxN(k,d));
    span=(hi+2)/2+2;
    Row* a[3][4];
    for(auto &v:a)for(auto &w:v)w=new Row(M,span);
    vector<List> X(span,List(M+1)),Y=X;
    for(int n=0;n<=M;++n){X[0][n]=1;Y[0][n]=n;}
    for(int r=1;r<=k1+2;r++){
        Row **v=a[r%3];
        for(int h=0;h<=r/2;++h)gen(r,h,M,X[h],Y[h],v);
        for(int d=0;d<4;++d){
            int k=r-1-(d==3);
            if(k<lo||k>hi||omit(k))continue;
            int u=k+(d==3),s=k+(!d),eps=d>=2;
            for(int n=u+s+2-eps;n<=maxN(k,d);n++){
                Ratio z(r,d,n,a[(r+1)%3][d],a[(r+2)%3][d],v[d]);
                if(p==2){
                    vector<Ratio> rows(1,z);two(rows,false);
                }else z.plain(false);
            }
        }
    }
    for(auto &v:a)for(auto w:v)delete w;
    long long small=count0;
    for(int k=lo;k<=hi;k++){
        if(omit(k) || (p>=25 && k>=34))continue;
        for(int d=0;d<4;d++){
            Input z(k,d);
            assert(z.N==maxN(k,d)+1);
            auto left=z.make(-1),mid=z.make(0),right=z.make(1);
            auto f=mul(mid,mid),g=mul(left,right);
            if(p==2){
                vector<Ratio> rows;
                rows.reserve(2*z.s+1);
                for(int i=0;i<=2*z.s;++i)rows.emplace_back(z,i,f,g);
                two(rows,true);
            }else{
                for(int i=0;i<2*z.s;++i)Ratio(z,i,f,g).plain(true);
            }
        }
    }
    assert(count0==passedQ+passedW+passedO);
    cout<<"PASS p "<<p<<" k "<<lo<<".."<<hi<<" finite "<<small
        <<" powers "<<count0-small<<" Q "<<passedQ<<" O "<<passedO
        <<" cap "<<passedW<<" extra "<<passedM<<" "<<subCount
        <<" smooth "<<farCount<<" two "<<allChecks<<" "<<checkedS<<"\n";
}
int main(int argc,char **argv){
    static_assert(numeric_limits<F>::is_iec559&&numeric_limits<F>::digits==53);
    static_assert(numeric_limits<B>::digits==64&&numeric_limits<B>::max_exponent==16384);
    assert(fegetround()==FE_TONEAREST);
    assert(argc==5);
    for(int i=0;i<cap;++i){
        choose[i][0]=choose[i][i]=1;
        for(int j=1;j<i;++j)choose[i][j]=choose[i-1][j-1]+choose[i-1][j];
    }
    int P=atoi(argv[1]),lo=atoi(argv[2]),hi=atoi(argv[3]);
    assert(2<=P&&P<=54&&(P==2?22:16)<=lo&&lo<=hi&&hi<=top);
    int i,j,m;long long u;
    ifstream in(argv[4]);assert(in);
    while(in>>i>>j>>u>>m){
       if(i>P||j>top+2)continue;
       roots[i][j]=u?B(u)/(1.e6L*P*P)*(1+0x1p-55L):0;
       if(i==P)skips[j]=m;
    }
    feclearexcept(FE_ALL_EXCEPT);
    run(P,lo,hi);
    if(fetestexcept(FE_UNDERFLOW|FE_OVERFLOW|FE_INVALID|FE_DIVBYZERO))return 3;
}
