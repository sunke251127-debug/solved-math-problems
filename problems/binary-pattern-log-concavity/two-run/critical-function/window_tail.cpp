// Remainder of the long-row test, 8 <= p <= 42, r odd, see 03-window-tail.md.
#include <iostream>
#include <iomanip>
#include <cmath>
#include <cfenv>
#include <algorithm>
#include <limits>
#include <cassert>
#ifdef __FAST_MATH__
#error "use strict arithmetic"
#endif
using namespace std;
using D=long double;
constexpr int K=130;
using A=D[K];
using B=A[K];
D comb[K][K];
void init(){
    static_assert(numeric_limits<D>::digits>=64);
    static_assert(numeric_limits<D>::max_exponent>=16384);
    assert(fegetround()==FE_TONEAREST);
    volatile D u=1,h=0x1p-63L;
    assert(u+h!=u&&u-h!=u);
    for(int n=0;n<K;++n){
        comb[n][0]=1;
        for(int j=1;j<=n;++j)comb[n][j]=comb[n-1][j]+comb[n-1][j-1];
    }
}
int p,r,s,ep,N;
D z;
B F,rows[3];
A C[3];
D Fmin=1;
void setup(){
    A unit={1};
    F[0][0]=1;
    for(int i=1;i<=min(p-1,r+2);++i)
        unit[i]=unit[i-1]*(p-i)*i/(D(i+1)*N);
    for(int i=1;i<=r+1;++i)for(int a=0;a<=r+2;++a){
        D h=0;
        for(int j=0;j<=min(a,p-1);++j)h+=unit[j]*comb[a][j]*F[i-1][a-j];
        F[i][a]=h;
    }
}
void build(int idx,int i,int l){
    D w=1;
    for(int g=0;g<=i/2;++g,w*=z){
        C[idx][g]=w*comb[i-g][g];
        auto& h=rows[idx][g];
        for(int a=0;a<=l;++a)h[a]=0;
        for(int b=0;b<=min(i-2*g,ep);++b){
            D m=w*comb[i-b-g][g]/(b?p:1);
            A h0={1};
            for(int q=l;q>=0;--q){
                int t=l-q;
                D lF=m*comb[l][q]*F[i-b-2*g][q];
                if(lF>0)for(int a=0;a<=t;++a)h[a]+=h0[a]*lF;
                if(q){
                    D numerator=D(N-p*(i-b-g)-t)/N;
                    assert(numerator>0);
                    for(int a=t+1;a>0;--a)h0[a]=h0[a]*numerator+h0[a-1];
                    h0[0]*=numerator;
                }
            }
        }
    }
}
using Co=D[2*K];
using Mat=Co[2*K];
Mat L,R;
Co W1,W2;
void conv(const A& a,int n,const A& b,int m,Co& c){
    for(int i=0;i<=n+m;++i)c[i]=0;
    for(int i=0;i<=n;++i)for(int j=0;j<=m;++j)c[i+j]+=a[i]*b[j];
}
void square(const B& a,int n,int d,const B& b,int m,int e,Mat& c){
    for(int i=0;i<=n+m;++i)for(int j=0;j<=d+e;++j)c[i][j]=0;
    for(int i=0;i<=n;++i)for(int j=0;j<=m;++j)
        for(int h=0;h<=d;++h){
            D u=a[i][h];
            for(int l=0;l<=e;++l)c[i+j][h+l]+=u*b[j][l];
        }
}
constexpr D EPS=2e-12L;
long long ntests;
bool compare(int a){
    D sl=0,sr=0,mn=1;
    int top=2*r-1;
    Co l={},h={};
    for(int t=0;t<=top;++t){
        for(int i=max(0,t-r);i<=min(r-1,t);++i)l[t]+=L[i][a]*W1[t-i];
        for(int i=max(0,t-r+1);i<=min(r,t);++i)h[t]+=R[i][a]*W2[t-i];
    }
    {
        bool good=true;
        sl=sr=0;mn=1;
        for(int t=0;t<=top;++t){
            ++ntests;
            sl+=l[t];sr+=h[t];

            if(!(sl>(1+EPS)*sr))good=false;
            mn=min(mn,(sl-sr)/sl);
        }
        if(good){Fmin=min(Fmin,mn);return true;}
    }
    cout<<setprecision(17)<<"bad "<<p<<" "<<r<<" "<<s<<" "<<ep<<" "<<a<<" "<<mn<<" "<<(sl-sr)/sl<<endl;
    return false;
}
bool check(int i){
    ep=(i<=2);
    s=r+(i==4)-(i==1);
    for(int a=0;a<=2;++a)build(a,r+a-1,s+a-1);
    int d=r/2;
    conv(C[0],d,C[2],d+1,W1);
    conv(C[1],d,C[1],d,W2);
    square(rows[1],d,s,rows[1],d,s,L);
    square(rows[0],d,s-1,rows[2],d+1,s+1,R);
    for(int a=2*s-2+ep;a>=0;--a)
        if(!compare(a))return false;
    return true;
}
int main(){
    init();
    int total=0,bad=0;
    while(cin>>p>>r>>N>>z){
        assert(p>=8&&p<=50 && r%2==1&&r+2<K&&z<=1100 && z>=1);
        setup();
        for(int i=1;i<=4;++i){++total;if(!check(i))++bad;}
    }
    cout<<"total "<<total<<" bad "<<bad<<" tests "<<ntests<<" margin "<<Fmin<<endl;
    return bad!=0;
}
