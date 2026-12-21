#pragma once
#include "two_curve_basis.hpp"
namespace box {
using Curve=std::vector<double>;
Curve part(const Block& x,int j,int sub=-1){
    Curve y(size);
    for(int k=0;k<size;k++)y[k]=x[k][j]-(sub<0?0:x[k][sub]);
    return y;
}
void der(Curve& x,int j){
    int n=dim[j],s=1;
    for(int l=j+1;l<4;l++)s*=dim[l];
    for(int l=0;l<size;l+=s*n)for(int b=0;b<s;b++){
        double r=0,t=0;
        for(int i=n-1;i>0;i--){
            int k=l+b+i*s;
            double y=2*i*x[k]+t;
            x[k]=r;t=r;r=y;
        }
        x[l+b]=.5*r;
    }
}
struct Renorm{
    double factor,extra;
    Renorm(const Data& a,int j,int k,int sub){
        F m=1,r=1;
        for(int t:{j,k})if(t>=0){
            m*=a.factor(t);r*=(dim[t]-1)*(dim[t]-1);
        }
        if(j==k&&k>=0)r/=3;
        factor=m;extra=double(m*r*(sub<0?4.1e-12L:8.2e-12L));
    }
};
struct Tval{
    // T_n at a midpoint enclosed via forward recurrence error.
    I x[4][212];
    int n[4];
    std::array<I,4> a;
    Tval(const Data& d,I H,I t,I q,I e):a(d.basis(H,t,q,e)){
        for(int j=0;j<4;j++){
            n[j]=1;
            x[j][0]=1;
            a[j]=meet(a[j],I(-1,1));
            x[j][1]=a[j];
        }
    }
    void fill(int j,int z){
        if(z<=n[j])return;
        I y=a[j];
        double b=(y.h+y.l)*.5,h=hi(max(y.h-b,b-y.l));
        double p=1,q=b;
        double s=mag(y),c=1;
        if(s<.999999){
            c=1/std::sqrt(1-s*s);
            if(!(sq(I(c*1.00001)).l*(1-s*s)>1.000001))c=300;
            else c*=1.0001;
        }else c=300;
        for(int i=2;i<=z;i++){
            double d=2*b*q-p;p=q;q=d;
            require(abs(d)<1.0001);
            double err=hi(i*min(c,double(i))*h+2e-15*i*i);
            x[j][i]={max(-1.,lo(d-err)),min(1.,hi(d+err))};
        }
        n[j]=z;
    }
};
struct Term{unsigned char a,b,c,d;double y;};
struct Series{
    std::vector<Term> data;
    double rad=0,tot=0;
    Id top{};
    Series()=default;
    Series(const Data& d,int dir,int j,int k,double target,int sub=-1){
        Renorm scale(d,j,k,sub);
        Curve x=part(d.data,dir,sub);
        double weighted=0;
        for(int i=0;i<size;i++)if(x[i]){
            auto r=index(i);double w=abs(x[i])*scale.factor;
            if(j>=0)w*=r[j]*r[j];
            if(k>=0)w*=r[k]*r[k];
            weighted+=w;
        }
        require(weighted<1e5);
        if(j>=0)der(x,j);
        if(k>=0)der(x,k);
        double bins[96]={};
        for(double& f:x)if(f){
            f*=scale.factor;
            double a=abs(f);
            tot+=a;
            int i=0;
            if(a<1e-25)i=95;
            else if(a<1)i=-std::ilogb(a);
            bins[i]+=a;
        }
        require(tot<1e5);
        int cut=95;
        double tail=0;
        while(cut>0&&tail+bins[cut]<target)tail+=bins[cut--];
        double lim=cut==95?0:std::ldexp(1.,-cut);
        int l=0;
        for(double a:x){
            if(a&&abs(a)>=lim){
                Id ix=index(l);
                for(int i=0;i<4;i++)top[i]=max(top[i],ix[i]);
                data.push_back({(unsigned char)ix[0],(unsigned char)ix[1],
                                (unsigned char)ix[2],(unsigned char)ix[3],a});
            }
            l++;
        }
        rad=scale.extra+1.000001*tail+1e-13*(1+weighted);
    }
    I operator()(Tval& x)const{
        for(int j=0;j<4;j++)x.fill(j,top[j]);
        double a=0,b=0;
        for(const auto& w:data){
            I D=x.x[0][w.a]*x.x[1][w.b]*x.x[2][w.c]*x.x[3][w.d]*w.y;
            a+=D.l;b+=D.h;
        }
        double z=rad+2e-16*data.size()*(1+tot);
        return pad(a-z,b+z);
    }
};
}
