// Compute Res_y(F,F_u) and Res_y(A,S) modulo a prime with a 2^18-th root.
// The input consists of row coefficients in u for each y power, then A,R,D.
// Output two arrays of residues (uint32_t little endian).
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif
using namespace std;
using U=uint32_t;
using W=uint64_t;
constexpr U p=PRIME;
constexpr int N=1<<18, M=24;
static_assert(p<100000000 && p%N==1 && 256ull*(p-1)*(p-1)<(1ull<<63));
using V=vector<U>;
inline U mul(U a,U b){return W(a)*b%p;}
inline U add(U a,U b){return a+b>=p?a+b-p:a+b;}
inline U sub(U a,U b){return a>=b?a-b:a+p-b;}
U power(U a,int n){
    U r=1;
    for(;n>0;n>>=1,a=mul(a,a))if(n&1)r=mul(a,r);
    return r;
}
U root(){
    for(U a=2;a<p;++a){
        U r=power(a,(p-1)/N);
        if(power(r,N/2)==p-1)return r;
    }
    abort();
}
V unit(U r){
    V b(N,1);
    for(int z=1;z<N/2;z<<=1){
        U a=power(r,N/(4*z));
        for(int j=z;j<2*z;++j)b[2*j]=b[j],b[2*j+1]=mul(b[j],a);
    }
    return b;
}
void ntt(V &a,const V& u,bool inv=false){
    for(int i=1,j=0;i<N;i++){
        int h=N>>1;
        for(;j&h;h>>=1)j^=h;
        j^=h;
        if(i<j)swap(a[i],a[j]);
    }
    for(int l=1;l<N;l<<=1){
        for(int j=0;j<N;j+=2*l)for(int i=0;i<l;++i){
            U a0=a[j+i],a1=mul(a[j+i+l],u[l+i]);
            a[j+i]=add(a0,a1);
            a[j+i+l]=sub(a0,a1);
        }
    }
    if(inv){
        reverse(a.begin()+1,a.end());
        U b=power(N,p-2);
        for(U& x:a)x=mul(x,b);
    }
}
inline int degree(U* a,int d){while(d>=0&&!a[d])--d;return d;}
// Degrees supplied are formal input degrees for the Sylvester matrix.
// Swap only if the leading coefficient of the second polynomial vanishes.
U resultant(U* a,int n,U* b,int m){
    if(!b[m]){
        if(!a[n])return 0;
        U v=resultant(b,m,a,n);
        return (m&n&1)&&v?p-v:v;
    }
    U out=1;
    if(n<m){
        // a[n] need not be a unit. Computing its remainder is unnecessary.
        int h=degree(a,n);
        if(h<0)return 0;
        if((n&m)&1)out=p-1;
        out=mul(out,power(b[m],n-h));
        swap(a,b);n=m;m=h;
    }
    while(m>0){
        U bm=b[m],ib=power(bm,p-2);
        for(int j=n-m;j>=0;--j){
            U v=mul(a[m+j],ib);
            for(int i=0;i<m;++i)a[j+i]=sub(a[j+i],mul(b[i],v));
        }
        int r=degree(a,m-1);
        if(r<0)return 0;
        if((n&m)&1)out=p-out;
        out=mul(out,n-r==2?mul(bm,bm):power(bm,n-r));
        swap(a,b);n=m;m=r;
    }
    return mul(out,power(b[0],n));
}
void product(const U* a,const U* b,U* f){
    W c[2*M+1]={};
    for(int i=0;i<=M;++i)for(int j=0;j<=M;++j)c[i+j]+=W(a[i])*b[j];
    for(int i=0;i<=2*M;++i)f[i]=c[i]%p;
}
V input(int d){
    V q(d+1);
    for(auto &v:q){cin>>v;assert(cin&&v<p);}
    return q;
}
struct Data{U a[3][2][M+1];};
int main(int argc,char**argv){
    assert(argc==3);
    int k;cin>>k;
    assert(k==114 || k==116);
    int deg=k+1+2*M;
    U w=root();V u=unit(w);
#ifdef _OPENMP
    omp_set_num_threads(atoi(argv[2]));
#endif
    vector<Data> val(N);
    for(int i=0;i<3;++i){
        vector<V> polys(2*M+2);
        for(int h=0;h<=M;++h){
            int d=2*(k+i)-1-2*h;
            V a=input(d),b(d);
            for(int j=1;j<=d;++j)b[j-1]=mul(j,a[j]);
            polys[h]=a;polys[h+M+1]=b;
        }
#pragma omp parallel for schedule(static)
        for(int j=0;j<2*M+2;++j){polys[j].resize(N);ntt(polys[j],u);}
#pragma omp parallel for schedule(static)
        for(int j=0;j<N;++j)for(int t=0;t<2;++t)for(int h=0;h<=M;++h)
            val[j].a[i][t][h]=polys[h+(M+1)*t][j];
    }
    V A=input(k/2),C=input(k+1),D=input(k);
    V f(N),g(N);
#pragma omp parallel for schedule(static)
    for(int i=0;i<N;++i){
        auto &t=val[i].a;
        U xx[2][2*M+1],yz[2][2*M+1],tmp[2*M+1];
        product(t[1][0],t[1][0],xx[0]);
        product(t[1][0],t[1][1],xx[1]);
        product(t[0][0],t[2][0],yz[0]);
        product(t[0][0],t[2][1],yz[1]);
        product(t[0][1],t[2][0],tmp);
        for(int j=0;j<=2*M;++j){
            xx[1][j]=add(xx[1][j],xx[1][j]);
            yz[1][j]=add(yz[1][j],tmp[j]);
        }
        U res[2][180];
        for(int h=0;h<2;++h){
            W a[180]={};
            for(int j=0;j<=2*M;++j){
                U v=xx[h][j],z=p-yz[h][j];
                for(int l=0;l<=k;++l)a[l+j]+=W(v)*C[l]+W(z)*D[l];
                a[k+1+j]+=W(v)*C[k+1];
            }
            for(int j=0;j<=deg;++j)res[h][j]=a[j]%p;
        }
        f[i]=resultant(res[0],deg,res[1],deg);
        U a[70];
        copy(A.begin(),A.end(),a);
        g[i]=resultant(a,k/2,t[1][0],M);
    }
    ntt(f,u,true);ntt(g,u,true);
    ofstream o(argv[1],ios::binary);
    o.write((char*)f.data(),4*N);
    o.write((char*)g.data(),4*N);
    o.close();
    assert(o);
    cout<<"mod "<<p<<" score "<<k<<" primitive "<<w<<" degrees "<<degree(f.data(),N-1)<<" "<<degree(g.data(),N-1)<<endl;
}
