// Generate candidates only. None of these floating point values certify a sign.
#include <cstdio>
#include <cmath>
#include <algorithm>
#include <cstdlib>
using namespace std;
using F=long double;
F ipow(F x,int d){
    F r=1;
    for(;d>0;d>>=1,x=x*x)if(d&1)r*=x;
    return r;
}
struct H{F f,d,dd,z,dz;};
H row(int i,F u,F z,int m=0){
    F c=1,sum=0,x=0,xx=0,l=0,xl=0;
    for(int g=0;g<=i/2 && u-g>0;g++){
        int d=2*i+m-1-2*g;
        F a=c;
        for(int h=0;h<=i-2*g && u-g-h>0 && a!=0;h++){
            F b=1/(u-g-h),v=d*b;
            sum+=a;x+=a*v;xx+=a*v*(d-1)*b;l+=a*g;xl+=a*v*g;
            if(fabsl(a)<1e-30L*sum && h>3)break;
            a*=-F(i-2*g-h)/(h+1)*ipow(max(0.L,1-b),d);
        }
        if(g==i/2||u-g<=1)break;
        F b=1/(u-g);
        c*=F((i-2*g)*(i-2*g-1))/((i-g)*(g+1))*z*d*(d-1)*b*b*ipow(1-b,d-2);
    }
    return {sum,x/sum,xx/sum-(x/sum)*(x/sum),l/sum/z,(xl/sum-x/sum*l/sum)/z};
}
void find(int k){
    F u=.211314208515543L*k+.22L,z=72.86858424092458L-335.55758L/k;
    int j=k+(1-k%2),branch=0;
    F gap,dx,dz,dd,d2;
    for(int step=0;step<16;++step){
        H a=row(k,u,z),b=row(k+1,u,z),c=row(k+2,u,z);
        int d=2*k+1;
        F r=(a.f/b.f)*(c.f/b.f)*d*(d-1)/(d+1)/(d+2);
        F power=1,prev=1,cr=1,pz=0,cz=0;
        for(int i=2;i<=j;++i){
            F t=cr+z*prev,dt=cz+prev+z*pz;
            prev=cr;cr=t;pz=cz;cz=dt;
        }
        for(int i=0;i<j;++i)power*=z;
        F t=(j+1)*power/cr/cr,Q=F(k+1)/(k+2),O=F(j+1)/(j+2)*(1-t);
        branch=O<Q;
        F D=min(Q,O),dl=branch?-F(j+1)/(j+2)*t*(j/z-2*cz/cr):0;
        gap=(k+1)*(1-r)-D;
        dx=a.d+c.d-2*b.d;
        dd=a.dd+c.dd-2*b.dd;
        d2=a.dz+c.dz-2*b.dz;
        dz=-(k+1)*r*(a.z+c.z-2*b.z)-dl;
        F zstep=-gap/dz;
        u+=-(dx+zstep*d2)/dd;z+=zstep;
        if(fabsl(gap)<1e-16L && fabsl(dx)<1e-16L)break;
    }
    printf("%d %d %.14Lf %.14Lf %.9Lf %.10Lf %.10Lf %.2Le %.2Le\n",k,branch,u,z,u/k,dz,-(k+1)*dd,gap,dx);
}
F other(int k,int m){
    F u=.21131L*k,z=72.875L;
    for(int n=0;n<6;n++){
        H a=row(k-1,u,z,m),b=row(k,u,z,m),c=row(k+1,u,z,m);
        F dx=a.d+c.d-2*b.d,dd=a.dd+c.dd-2*b.dd;
        u-=dx/dd;
    }
    return u;
}
int main(int argc,char**argv){
    for(int k=114;k<=384;++k){
        if(argc>1)printf("%d %.13Lf %.13Lf\n",k,other(k,1),other(k,2));
        else find(k);
    }
}
