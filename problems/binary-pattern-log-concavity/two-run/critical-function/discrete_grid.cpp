// Finite lattice certificate for the intermediate rectangle, k=5..239.
// Arithmetic details and proof are in 03-discrete-grid.md.
#include <algorithm>
#include <array>
#include <iostream>
#include <iomanip>
#include <vector>
#include <limits>
#include <cfenv>
#include <cstdlib>
#include <stdexcept>
#include <cmath>
#ifdef __FAST_MATH__
#error strict IEEE arithmetic needed
#endif
using D=long double;using LL=long long;
using std::min;using std::max;using std::vector;using std::abs;
using Range=std::pair<LL,LL>;
constexpr int LIMIT=241,G=124;
constexpr LL S=1LL<<23, T=1LL<<35;
constexpr LL TOP=(70151*T+999)/1000;
constexpr D V=0.00000263L;
constexpr D PAD=3e-12L;
int k,r,s,j,dir,ep;
LL neval,nrow,nleaf;
D bin[1500][LIMIT+5];
D positive(D x){return max(0.L,x);}
D sq(D x){return x*x;}
void init(){
    static_assert(std::numeric_limits<D>::digits>=64);
    static_assert(std::numeric_limits<D>::max_exponent>=16384);
    if(std::fegetround()!=FE_TONEAREST)throw std::logic_error("rounding");
    volatile D one=1.L,h=0x1p-63L;
    if(one+h==one||one-h==one)throw std::logic_error("mantissa");
    for(int n=0;n<1500;++n){
        bin[n][0]=1;
        for(int h=1;h<=min(n,LIMIT+4);++h)bin[n][h]=bin[n-1][h]+bin[n-1][h-1];
    }
}
#ifdef SINGLE_GRID
D single_allow(D);
#endif
D allow(LL Z){
    D z=D(Z)/T;
    D a=1,b=1,t=z;
    for(int i=2;i<=j;++i){D x=b+z*a;a=b;b=x;t*=z;}
    D ref=max(D(k+1)/(k+2),1-D(j+1)/(j+2)/(k+1)*(1-(j+1)*t/(b*b)));
#ifdef RECOVERY_GRID
    // k>=116 uses j=115 and only the odd branch at 200..400.
    if(k>=116)ref=1-D(j+1)/(j+2)/(k+1)*(1-(j+1)*t/(b*b));
#endif
#ifdef SINGLE_GRID
    if(k>=88)ref=max(ref,1-single_allow(z)/(k+1));
#endif
    return ref;
}
struct Jet{
    // g/g0=1+a*w+b*w^2+c*w^3 + error; A..E are successive Taylor remainder bounds
    D p,a,b,c,A,B,C,E,du2;
};
struct Grad{
    D a,b,c,t;
};
Grad divide(const Jet& p,D h0,D h1,D h2,D h3){
    const D x=h0/p.p,y=h1/p.p,z=h2/p.p,q=h3/p.p;
    if(!(x>=0 && x<=1024 && abs(y)<=1024 && abs(z)<=1024 && q>=0 && q<=1024))
        throw std::logic_error("gradient too large");
    D a=x,b=y-x*p.a,c=z-x*p.b-b*p.a;
    D e=(q+abs(a)*p.C+abs(b)*p.B+abs(c)*p.A)/(1-p.A);
    return {a,b,c,e+2e-10L};
}
D delta(const Grad& u,const Grad& v){
    return v.a-u.a+positive(v.b-u.b)+positive(v.c-u.c)+v.t+u.t+2e-10L;
}
// Normalized row ratio. Use 0<=wmin<=w=1/(V*p)<=1.
struct Ratio{
    D x,a,b,c,tail,lo,hi;
    D bound(D wmin)const{
        D d=max(a,wmin*a)+max(b,wmin*wmin*b)+max(c,wmin*wmin*wmin*c)+tail;
        return x*(1+d/(d>=0?lo:hi))*(1+PAD);
    }
};
D fourth(const Jet& x,const Jet& y){
    return x.E*(1+y.A)+y.E+abs(x.a)*y.C+abs(x.b)*y.B+abs(x.c)*y.A;
}
Ratio ratio(const Jet& x,const Jet& y,const Jet& z){
    D r=(x.p/y.p)*(z.p/y.p);
    if(!(r>0 && r<1e5L))throw std::logic_error("ratio");
    return {r,x.a+z.a-2*y.a,x.b+z.b+x.a*z.a-2*y.b-y.a*y.a,
        x.c+z.c+x.a*z.b+x.b*z.a-2*(y.c+y.a*y.b),
        fourth(x,z)+fourth(y,y)+PAD,sq(1-y.A),sq(1+y.A)};
}
struct Eval{
    D base[3],low[3],up[3],mu0;
    Ratio R;
    Grad du,dz;
};
struct Row{
    LL u;
    int m[3];
    // Per g: base and absolute Taylor bounds at orders 1..4, signed orders 1..3,
    // then F'' majorant. Central row also needs the first derivative and Euler derivative.
    D c[3][9][G]{},du[4][G]{},mu[4][G]{},au[2][G]{};
    Row(LL a):u(a){
        ++nrow;
        const int q=u/S;
        D t=D(u%S)/S;
        D b[2*LIMIT+8]={};
        b[0]=1;
        for(int n=0;n<=r+s+2;++n){
            if(n){
                D inv=1/D(n);
                for(int h=min(n,q);h>0;--h)
                    b[h]=((h+t)*b[h]+(n+1-h-t)*b[h-1])*inv;
                b[0]=(b[0]*t)*inv;
            }
            for(int a=0;a<=2;++a){
                int i=r-1+a,l=s-1+a;
                for(int e=0;e<=ep;++e){
                    int h=i+l-e-n;
                    if(h<0)continue;
                    // Here n = i-e+l-2*g-d for d the number of u-derivatives.
                    for(int d=h%2;d+e<=4 && d<=h;d+=2){
                        int g=(h-d)/2;
                        if(2*g>i-e||g>q)continue;
                        D f=0;
                        for(int z=0;z<=min(n,q-g);++z)
                            f+=b[z]*bin[q-g-z+l-d][l-d];
                        f*=bin[i-e-g][g];
                        if(e)f*=V;
                        if(d==2)c[a][8][g]+=f;
                        D beta=V*D(n+d-1)/2;
                        D T0=f;
                        for(int h0=1;h0<d;++h0)T0*=beta/h0;
                        if(a==1 && d>0)du[d-1+e][g]+=(d-1+e==3||d%2==1)?T0:-T0;
                        if(a==1&&d>0&&d+e>=2&&d+e<=3)au[d+e-2][g]+=T0;
                        if(d)T0*=beta/d;
                        int m=d+e;
                        c[a][m][g]+=T0;
                        if(m>=1&&m<=3)c[a][4+m][g]+=d%2?-T0:T0;
                        if(a==1 && m<=3)mu[m][g]+=(m==3||d%2==0)?g*T0:-g*T0;
                    }
                }
            }
        }
        for(int a=0;a<3;++a)m[a]=min((r+a-1)/2,q);
    }
    Eval at(LL Z)const{
        ++neval;
        D z=D(Z)/T;
        Jet p[3];Eval e;
        for(int a=0;a<3;++a){
            D b[9]={};
            for(int g=m[a];g>=0;--g){
                for(int h=0;h<9;++h)b[h]=b[h]*z+c[a][h][g];
            }
            D r=1/b[0];
            if(!(b[0]>0&&max(max(b[1],b[2]),max(b[3],b[4]))*r<.45L))
                throw std::logic_error("row jet bound");
            p[a]={b[0],b[5]*r,b[6]*r,b[7]*r,b[1]*r,b[2]*r,b[3]*r,b[4]*r,b[8]};
            e.low[a]=b[0]-b[1]; e.up[a]=b[8];e.base[a]=b[0];
        }
        D a[4]={},b[4]={},au1=0,au2=0;
        for(int g=m[1];g>=0;--g){
            au1=au1*z+au[0][g];au2=au2*z+au[1][g];
            for(int h=0;h<4;++h){a[h]=a[h]*z+du[h][g];b[h]=b[h]*z+mu[h][g];}
        }
        if(!(max(au1,au2)<1024*p[1].p))throw std::logic_error("gradient scale");
        e.du=divide(p[1],a[0],a[1],a[2],a[3]);
        e.dz=divide(p[1],b[0],b[1],b[2],b[3]);
        e.mu0=b[0]+abs(b[1])+abs(b[2])+b[3]+p[1].p*PAD; // rough upper via gradient evaluated at right edge (see below)
        e.R=ratio(p[0],p[1],p[2]);
        return e;
    }
};
struct Pair{
    Eval l,h;
    D allow0;
};
Pair column(const Row& u,const Row& v,LL z){
    return {u.at(z),v.at(z),allow(z)*(1-PAD)};
}
struct Test{ D score,eu,ez,du,dz,slack; };
Test test(LL l,LL h,LL a,LL b,const Pair& A,const Pair& B){
    D dx=D(h-l)/S;
    D kappa=0,eta=0;
    for(int i=0;i<3;++i){
        D d=(B.h.up[i]/A.l.low[i])*(1+PAD);
        kappa+=(i==1?2:1)*d/(s+i-2);
        if(i==1)eta=(r+s+1)*(V*V/24)*d*(1+PAD);
    }
    D xu=(sq(dx)/8)*kappa*(1+PAD);
    D eu=positive(xu+dx*max(delta(A.l.du,A.h.du),delta(B.l.du,B.h.du))/2)+PAD;
    D ez=a?positive(max(delta(A.l.dz,B.l.dz),delta(A.h.dz,B.h.dz)))
                       *(D(b-a)/a)*.5L*(1+PAD)
          :2*B.h.mu0/A.l.low[1]*(1+PAD);
    D E=(eu+ez)*(1+PAD)+PAD;
    #ifdef FRONTIER_EMBED
    D minv=0;
#else
    D minv=positive((D(a)/T-70.136154L)/.01451L);
#endif
    D R=max(max(A.l.R.bound(minv),A.h.R.bound(minv)),
            max(B.l.R.bound(minv),B.h.R.bound(minv)));
    D slack=A.allow0-R;
    D score= -1;
    if(eta<.5L&&E<.9L){
        score=A.allow0*(1-E)*sq(1-eta)*(1-PAD)-R;
    }
    return {score,eu+eta*2,ez,
        A.h.base[1]/A.l.base[1],B.l.base[1]/A.l.base[1],slack};
}
void solve(const Row& u,const Row& v,const vector<Range>& left){
    vector<Range> children;
    auto add=[&](LL a,LL b){
        if(!children.empty()&&children.back().second==a)children.back().second=b;
        else children.push_back({a,b});
    };
    auto step=[&](auto&& self,LL a,LL b,const Pair& A,const Pair& B)->void{
        auto t=test(u.u,v.u,a,b,A,B);
        if(t.score>0){++nleaf;return;}
        bool splitU=t.eu>t.ez+(B.allow0-A.allow0);
        if(t.du>2||t.dz>2)splitU=t.du>t.dz;
        if(t.slack<0 && t.du<=2 && t.dz<=2 && a){
            // In the thin top strip a low left endpoint permits more v than the right one.
            if(a>=70*T && t.ez>0.05L*t.eu)splitU=false;
            else splitU=t.eu>t.ez;
        }
        if((splitU||b-a<=1)&&v.u-u.u>1){add(a,b);return;}
        if(b-a<=1){
            std::cerr<<std::setprecision(18)<<"unresolved k dir u z "<<k<<" "<<dir<<" "
                     <<D(u.u)/S<<" "<<D(a)/T<<" slack "<<t.slack<<" eu "<<t.eu<<" ez "<<t.ez<<"\n";
            std::exit(1);
        }
        LL m=(a+b)/2;
        auto C=column(u,v,m);
        self(self,a,m,A,C);self(self,m,b,C,B);
    };
    for(auto h:left)step(step,h.first,h.second,column(u,v,h.first),column(u,v,h.second));
    if(!children.empty()){
        LL m=(u.u+v.u)/2;
        Row w(m);
        solve(u,w,children);solve(w,v,children);
    }
}
void run(int kval,int which){
    k=kval;dir=which;
    r=k+(dir==1);s=k+(dir==4);ep=dir<=2;j=k+!(k%2);
    LL end=(5*r+8)*S/2;
    LL a=max(S,k*S/100);
    auto cover=[&](LL b,LL hi){
        if(b>a){
            Row u(a),v(b);
            solve(u,v,{{0,hi}});
            a=b;
        }
    };
    if((k==114||k==116)&&dir==1){
        cover(24*S+(k==114?31:86)*S/128,TOP);
        cover(24*S+(k==114?43:97)*S/128,70*T+T/8);
    }
    cover(end,TOP);
}
#ifndef FRONTIER_EMBED
int main(int argc,char**argv){
    init();
    int low=argc>=3?std::atoi(argv[1]):5;
    int high=argc>=3?std::atoi(argv[2]):239;
    int d=argc==4?std::atoi(argv[3]):0;
    if(low<5||high>239||high<low||d<0||d>4)return 2;
    for(int i=low;i<=high;++i){
        neval=nrow=nleaf=0;
        for(int t=1;t<=4;++t)if(!d||t==d)run(i,t);
        std::cout<<"k "<<k<<" rows "<<nrow<<" eval "<<neval<<" leaves "<<nleaf<<std::endl;
    }
}

#endif
