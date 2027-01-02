#pragma once
#include "two_saddle_sample.hpp"
#include <vector>
#include <algorithm>
#include <cstdio>
namespace iso {
using V=std::array<F,4>;
using IV=std::array<int64_t,4>;
using Shape=std::array<int,4>;
using Table=std::vector<V>;
#ifdef INNER_BAND
constexpr Shape raw{10,29,196,92},aux{6,10,40,26};
constexpr Shape grid{40,142,412,135};
inline F coordH(F a){return .42L+.2L*a;}
inline F coordT(F a){return 17.L+4.L*a;}
inline F coordQ(F a){return .073L*a;}
inline F coordE(F a){return .8875L+.0775L*a;}
#else
constexpr Shape raw{10,26,212,64},aux{5,7,48,18};
// Coordinates H, t, 2 q²/(.107)²-1 and e, all rescaled to [-1,1].
constexpr Shape grid{30,108,460,115};
inline F coordH(F a){return .15L*(1+a);}
inline F coordT(F a){return 13.625L+2.625L*a;}
inline F coordQ(F a){return .107L*a;}
inline F coordE(F a){return .875L+.075L*a;}
#endif
constexpr F scale=0x1p60L;
int count(Shape s){return s[0]*s[1]*s[2]*s[3];}
void addv(V&d,const V&a,F c){for(int i=0;i<4;i++)d[i]+=c*a[i];}
inline F cosine(int i,int k,int n){
    int j=((2*i+1)*k)%(4*n);
    if(j>2*n)j=4*n-j;
    if(j>n)return -cs(PI*(2*n-j)/(2*n));
    return cs(PI*j/(2*n));
}
struct Matrix{
    int m,n;
    std::vector<F> a;
    Matrix(int m,int n,bool forward=false,int start=0,int total=0):m(m),n(n),a(m*n){
        if(forward){
            for(int i=0;i<m;i++)for(int j=0;j<n;j++)
                a[i*n+j]=cosine(j,i,n)*(i?2:1)/n;
        }else{
            for(int i=0;i<m;i++)for(int j=0;j<n;j++)
                a[i*n+j]=cosine(i+start,j,total?total:m);
        }
    }
};
Table transform(const Table& x,const Shape& s,int axis,const Matrix& a){
    int W=1;
    for(int j=axis+1;j<4;j++)W*=s[j];
    int A=count(s)/W/a.n;
    Table y(A*W*a.m);
    constexpr int block=36;
    for(int i=0;i<A;i++)for(int s=0;s<W;s+=block){
        int top=min(W-s,block);
        const V* in=x.data()+i*a.n*W+s;
        for(int j=0;j<a.m;j++){
            V* z=y.data()+i*a.m*W+j*W+s;
            auto row=a.a.data()+j*a.n;
            if(W==1){
                V temp{};
                for(int k=0;k<a.n;k++)addv(temp,in[k],row[k]);
                *z=temp;
            }else for(int k=0;k<a.n;k++){
                F w=row[k];
                const V* b=in+k*W;
                for(int l=0;l<top;l++)addv(z[l],b[l],w);
            }
        }
    }
    return y;
}
inline Vec* sample(F H,F t,F q,const std::vector<F>&e,Vec *a){
    for(int j=0;j<(int)e.size();j++)a[j]=init();
    Base b(t,H);
    for(int j=1;j<=edge;j++){
        Knot w(b,q,j);
        for(int l=0;l<(int)e.size();l++)add(a[l],e[l],b,w);
    }
    for(int j=0;j<(int)e.size();j++)finish(a[j]);
    return a;
}
inline void info(const Table&a,Shape s,const char* label){
    int terms=0;
#ifdef INNER_BAND
    std::array<F,4> rho{3.25L,1.4L,1.1236L,1.5L};
#else
    std::array<F,4> rho{6.,1.62L,1.1236L,2.05L};
#endif
    F sn=0,dt=0,base=0;V moment{},weight{};
    for(int j=0;j<(int)a.size();j++){
        F v=0;
        for(F x:a[j])v=max(v,abs(x));
        if(v==0)continue;
        terms++;sn+=v;
        int i=j;
        for(int l=3;l>=0;l--){
            int b=i%s[l];i/=s[l];
            weight[l]+=v*std::pow(rho[l],b);
            moment[l]+=v*b*b;
        }
    }
    std::cout<<label<<" terms "<<terms<<" norm "<<sn<<" weights";
    for(F e:weight)std::cout<<" "<<e;
    std::cout<<" m2";
    for(F e:moment)std::cout<<" "<<e;
    std::cout<<std::endl;
}
inline void quantize(Table& a,FILE*out){
    for(V&x:a){
        IV z;
        for(int k=0;k<4;k++){
            assert(abs(x[k])<4);
            z[k]=std::llround(x[k]*scale);
            if(abs(z[k])<2)z[k]=0;
            x[k]=z[k]/scale;
        }
        if(std::fwrite(&z,sizeof(z),1,out)!=1)std::abort();
    }
}
inline Table load(FILE* in,Shape s){
    Table a(count(s));
    for(V& x:a){
        IV z;if(std::fread(&z,sizeof(z),1,in)!=1)std::abort();
        for(int k=0;k<4;k++)x[k]=z[k]/scale;
    }
    return a;
}
inline void produce(FILE* out){
    Table x(count(raw)),y(count(raw));
    std::vector<F> e;
    for(int j=0;j<raw[3];j++)e.push_back(coordE(node(j,raw[3])));
    Vec vals[raw[3]];
    int d=0;
    for(int j=0;j<raw[0];j++)for(int k=0;k<raw[1];k++)for(int l=0;l<raw[2];l++){
        F q=coordQ(node(l,2*raw[2]));
        sample(coordH(node(j,raw[0])),coordT(node(k,raw[1])),q,e,vals);
        for(int i=0;i<raw[3];i++,d++)for(int h=0;h<4;h++){
            x[d][h]=result(vals[i],h,q); y[d][h]=vals[i][3*h];
        }
        if(d%(count(raw)/10)==0)std::cerr<<"tenths "<<d/(count(raw)/10)<<"\n";
    }
    for(int j=0;j<4;j++){
        x=transform(x,raw,j,Matrix(raw[j],raw[j],true));
        std::cerr<<"fit axis "<<j<<"\n";
    }
    quantize(x,out);info(x,raw,"G");
    x.clear();x.shrink_to_fit();
    Shape s=raw;
    for(int j=0;j<4;j++){
        y=transform(y,s,j,Matrix(aux[j],s[j],true));
        s[j]=aux[j];
    }
    quantize(y,out);info(y,s,"I");
}
}
