#pragma once
#define TWO_STRUCTURE_HELPERS_ONLY
#include "two_structure_integral.cpp"
#undef TWO_STRUCTURE_HELPERS_ONLY
#include <cstdio>
#include <memory>
#include <fstream>
#include <utility>
namespace box {
using F=long double;
using continuous_test::operator<<;
using continuous_test::sym;
using Id=std::array<int,4>;
using D=std::array<double,4>;
using Block=std::vector<D>;
#ifdef INNER_BAND
constexpr Id dim={10,29,196,92};
constexpr int size=10*29*196*92;
#else
constexpr Id dim={10,26,212,64};
constexpr int size=10*26*212*64;
#endif
void require(bool a){if(!a) throw std::runtime_error("failed condition");}
struct Rng {int l,u,r;};
constexpr Rng panels[]={{1100,1300,88},{1300,1375,88},{1375,1425,88},
    {1425,1475,100},{1475,1525,125},{1525,1575,155},{1575,1625,190}};
Id index(int i){
    Id b;
    for(int j=3;j>=0;j--)b[j]=i%dim[j],i/=dim[j];
    return b;
}
double norm(const D& a){
    return max(max(abs(a[0]),abs(a[1])),max(abs(a[2]),abs(a[3])));
}
Block original(const char* name){
    std::ifstream in(name,std::ios::binary);
    Block x(size);
    for(auto &a:x){
        int64_t d[4];in.read((char*)d,sizeof d);
        for(int k=0;k<4;k++)a[k]=d[k]*0x1p-60;
    }
    require(!!in);
    return x;
}
struct Affine{
    int n;
    std::vector<double> a;
    // Column j = Chebyshev coefficients of T_j(alpha + beta*x).
    Affine(int n,F alpha,F beta):n(n),a(n*n){
        require(std::numeric_limits<F>::digits==64);
        std::vector<F> u(n),v(n),w(n);
        u[0]=1;v[0]=alpha;v[1]=beta;
        a[0]=1;a[n]=alpha;a[n+1]=beta;
        for(int i=2;i<n;i++){
            F s=0;
            for(int j=0;j<=i;j++){
                F b=(j?v[j-1]:0)+(j==1?v[0]:0)+(j+1<n?v[j+1]:0);
                w[j]=2*alpha*v[j]+beta*b-u[j];
                s+=abs(w[j]);
                a[n*i+j]=w[j];
            }
            require(s<22);
            u.swap(v);v.swap(w);
        }
    }
};
Block shrink(const Block& x,int j,F alpha,F beta){
    int n=dim[j],s=1;
    for(int l=j+1;l<4;l++)s*=dim[l];
    Affine mat(n,alpha,beta);
    Block y(size);
    double m=0,r=0;
    for(int l=0;l<size;l+=s*n)for(int k=0;k<n;k++){
        const D* in=x.data()+l+k*s;
        const double* row=mat.a.data()+n*k;
        for(int z=0;z<s;z++){
            double h=norm(in[z]);
            if(h==0)continue;
            m+=h;r+=h*k*k;
            for(int i=0;i<=k;i++){
                D& out=y[l+i*s+z];
                double w=row[i];
                for(int b=0;b<4;b++)out[b]+=w*in[z][b];
            }
        }
    }
    require(m<2.99&&r<20);
    return y;
}
#ifdef INNER_BAND
struct Data{
    Block data;
    int l,u;
    bool narrow;
    Data(const Block&a,int l,int u,bool thin):l(l),u(u),narrow(thin){
        data=shrink(a,1,(l+u-3400)/800.L,(u-l)/800.L);
        if(narrow)data=shrink(data,3,-7.L/31,8.L/31);
    }
    F factor(int j)const{
        if(j==0)return 5.L;
        if(j==1)return 200.L/(u-l);
        if(j==2)return 2000000.L/5329;
        return narrow?50.L:400.L/31;
    }
    std::array<I,4> basis(I H,I t,I q,I e)const{
        return {5*H-I(21)/10,(200*t-u-l)/(u-l),q*2000000/5329-1,narrow?(100*e-87)/2:(400*e-355)/31};
    }
};
#else
// The transformed polynomial acts only on the indicated subbox.
struct Data{
    Rng panel;
    bool narrow;
    Block data;
    Data(const Block& original,Rng p,bool narrow):panel(p),narrow(narrow){
        auto a=shrink(original,1,(p.u+p.l-2725)/525.L,(p.u-p.l)/525.L);
        if(p.r>88){
            F q=1000000.L/(11449*p.r);
            a=shrink(a,2,q-1,q);
        }
        if(narrow)a=shrink(a,3,2.L/15,1.L/3); // e=.885+.025x
        data=std::move(a);
    }
    F factor(int j)const{
        if(j==0)return 20.L/3;
        if(j==1)return 200.L/(panel.u-panel.l);
        if(j==2)return panel.r>88?2*panel.r:2000000.L/11449;
        return narrow?40.L:40.L/3;
    }
    std::array<I,4> basis(I H,I t,I q,I e)const{
        return {H*20/3-1,(200*t-(panel.u+panel.l))/(panel.u-panel.l),
            panel.r>88?q*(2*panel.r)-1:q*2000000/11449-1,
            narrow?(1000*e-885)/25:(1000*e-875)/75};
    }
};
#endif
}
