// Finite lattice certificate for the intermediate rectangle, 12<=k<=95, 251<=p<=2622.
// Arithmetic details and proof are in 03-window-grid.md.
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
constexpr int LIMIT=97,G=50;
constexpr LL S=1LL<<23, T=1LL<<35;
LL top[2624],TOP;
constexpr D V=0.004L;
constexpr D PAD=8e-11L;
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
D allow(LL Z){
    D z=D(Z)/T;
    D a=1,b=1,t=z;
    for(int i=2;i<=j;++i){D x=b+z*a;a=b;b=x;t*=z;}
    return max(D(k+1)/(k+2),1-D(j+1)/(j+2)/(k+1)*(1-(j+1)*t/(b*b)));
}
#ifdef SMALLCOL
constexpr int M=11,L=8;
#else
constexpr int M=16,L=8;
#endif
struct Poly{D a[M+1];}; // last is an absolute remainder
struct Grad{D a[L+1];};
D mass(const Poly& x){
    D s=0;for(int i=1;i<=M;++i)s+=abs(x.a[i]);return s;
}
Poly product(const Poly& x,const Poly& y){
    Poly z={};z.a[0]=1;
    D h=0;
    for(int i=0;i<M;++i){
        for(int j=0;j<=i;++j)if(i)z.a[i]+=x.a[j]*y.a[i-j];
        h+=abs(y.a[M-i]);z.a[M]+=abs(x.a[i])*h;
    }
    z.a[M]+=x.a[M]*(1+h);
    return z;
}
D lower(const Poly& q){
    D a=1-mass(q);
    if(a>.55L)return a-PAD;
    for(int n:{4,16,64}){
        a=1;
        for(int i=0;i<n;++i){
            D x=-q.a[M];
            for(int j=M-1;j>=0;--j)x=q.a[j]+x*D(i+(x<0))/n;
            a=min(a,x);
        }
        if(a>.135L)return a-PAD;
    }
    if(a<.05L)throw std::logic_error("very small correction");
    return a-PAD;
}
struct Ratio{
    Poly r;D x;
    D bound(D a)const{
        D ans=0,p=a,q=0,m=r.a[1];
        for(int i=1;i<M;++i){
            ans+=max(r.a[i],r.a[i]*p);
            q+=r.a[i]*p;
            p*=a;
            if(i>1)m+=positive(r.a[i])*i;
        }
        return x*(1+r.a[M]+min(ans,q+(1-a)*positive(m))+PAD)*(1+PAD);
    }
};
Ratio ratio(const Poly& x,const Poly& y,const Poly& z,D base){
    Poly X=product(x,z),Y=product(y,y),q={};
    D tail=X.a[M]+Y.a[M],h=Y.a[M],s=0;
    for(int i=1;i<M;++i){
        D v=X.a[i]-Y.a[i];
        for(int j=1;j<i;++j)v-=q.a[j]*Y.a[i-j];
        q.a[i]=v;
        s+=abs(v);
        h+=abs(Y.a[M-i]); tail+=abs(v)*h;
    }
    if(!(s<.5L&&base>0&&base<10))throw std::logic_error("bad quotient");
    q.a[M]=(tail+PAD)/sq(lower(y));
    return {q,base};
}
Grad divide(Grad v,const Poly& p){
    D e=v.a[L];
    for(int i=0;i<L;++i){
        D x=v.a[i];
        for(int j=0;j<i;++j)x-=v.a[j]*p.a[i-j];
        v.a[i]=x;
        D h=0;
        for(int j=L-i;j<=M;++j)h+=abs(p.a[j]);
        e+=abs(x)*h;
    }
    D sum=0;
    for(int i=0;i<L;++i)sum+=abs(v.a[i]);
    if(!(sum<800))throw std::logic_error("gradient");
    v.a[L]=(e+2e-9L)/lower(p);
    return v;
}
D delta(const Grad& a,const Grad& b){
    D h=b.a[0]-a.a[0];
    for(int i=1;i<L;++i)h+=positive(b.a[i]-a.a[i]);
    return h+a.a[L]+b.a[L]+2e-9L;
}
struct Eval{
    D base[3],low[3],up[3],mu0,err;
    Ratio R;
    Grad du,dz;
};
struct Row{
    LL u;
    int m[3];
    D c[3][M+3][G]{},du[L+2][G]{},mu[L+1][G]{},tail[G]{};
    Row(LL a):u(a){
        ++nrow;
        const int q=u/S;
        D t=D(u%S)/S;
        D b[2*LIMIT+8]={};
        b[0]=1;
        // Shift coefficients depend on row, prefix, derivative and g.
        // Use the actual f-derivative, without differentiating its shift here.
        for(int n=0;n<=r+s+2;++n){
            if(n){
                D inv=1/D(n);
                for(int h=min(n,q);h>0;--h)b[h]=((h+t)*b[h]+(n+1-h-t)*b[h-1])*inv;
                b[0]=(b[0]*t)*inv;
            }
            for(int a=0;a<=2;++a){
                int i=r-1+a,l=s-1+a;
                for(int e=0;e<=ep;++e){
                    int h=i+l-e-n;
                    if(h<0)continue;
                    for(int d=h%2;d+e<=M && d<=h;d+=2){
                        int g=(h-d)/2;
                        if(2*g>i-e||g>q)continue;
                        D f=0;
                        for(int z=0;z<=min(n,q-g);++z)f+=b[z]*bin[q-g-z+l-d][l-d];
                        f*=bin[i-e-g][g];
                        if(e)f*=V;
                        D D0=n+d;
                        D C1=(D0+1)/24;
                        D C2=(D0+1)*(5*D0+7)/5760;
                        D C3=(D0+1)*(35*D0*D0+112*D0+93)/2903040;
                        if(d==2)c[a][M+1][g]+=f/(l-1);
                        if(d==6){
                            c[a][M+1][g]+=sq(sq(V))*C2*f/(l-5);
                            if(a==1)tail[g]+=sq(sq(V))*sq(V)*C3*f;
                        }
                        D w=(D(q-g)+t+1+a-D(e)/2)*V;
                        D pp[M+1]={1};
                        for(int l0=1;l0<=d;++l0)pp[l0]=pp[l0-1]*w/l0;
                        auto coeff=[&](int j,bool pos){
                            D x=pp[j];
                            if(j>=2)x+=(pos?1:-1)*C1*V*V*pp[j-2];
                            if(j>=4)x+=C2*sq(sq(V))*pp[j-4];
                            return (pos||j%2==0)?x*f:-x*f;
                        };
                        int m=d+e;
                        D unsigned0=coeff(d,true),signed0=coeff(d,false);
                        c[a][M+2][g]+=unsigned0;
                        c[a][m][g]+=m==M?unsigned0:signed0;
                        if(a==1){
                            if(d>0 && m-1<=L){
                                D v1=coeff(d-1,true);
                                du[L+1][g]+=v1;
                                du[m-1][g]+=m-1==L?v1:coeff(d-1,false);
                            }
                            if(m<=L)mu[m][g]+=g*(m==L?unsigned0:signed0);
                        }
                    }
                }
            }
        }
        for(int a=0;a<3;++a)m[a]=min((r+a-1)/2,q);
    }
    Eval at(LL Z)const{
        ++neval;
        D z=D(Z)/T;
        Poly p[3];Eval e;
        for(int a=0;a<3;++a){
            D b[M+3]={};
            for(int g=m[a];g>=0;--g){
                for(int h=0;h<M+3;++h)b[h]=b[h]*z+c[a][h][g];
            }
            D r=1/b[0];p[a].a[0]=1;
            for(int h=1;h<=M;++h)p[a].a[h]=r*b[h];
            D s=mass(p[a]);
            if(!(b[0]>0 && b[M+2]*r<8 && s<6)){
                std::cerr<<"row failure "<<k<<" "<<dir<<" "<<D(u)/S<<" "<<z<<" "<<s<<" "<<b[M+2]*r<<"\n";
                std::exit(1);
            }
            e.low[a]=b[0]*lower(p[a]); e.up[a]=b[M+1];e.base[a]=b[0];
        }
        Grad A={},B={};D au=0,err=0;
        for(int g=m[1];g>=0;--g){
            au=au*z+du[L+1][g];err=err*z+tail[g];
            for(int h=0;h<=L;++h){A.a[h]=A.a[h]*z+du[h][g];B.a[h]=B.a[h]*z+mu[h][g];}
        }
        if(!(au<600*e.base[1]))throw std::logic_error("gradient scale");
        e.mu0=0;e.err=err;
        for(int i=0;i<=L;++i){e.mu0+=abs(B.a[i]);A.a[i]/=e.base[1];B.a[i]/=e.base[1];}
        e.mu0+=e.base[1]*PAD;
        e.du=divide(A,p[1]);e.dz=divide(B,p[1]);
        e.R=ratio(p[0],p[1],p[2],(e.base[0]/e.base[1])*(e.base[2]/e.base[1]));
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
        kappa+=(i==1?2:1)*d;
        if(i==1)eta=B.h.err/A.l.low[1]*(1+PAD);
    }
    D xu=(sq(dx)/8)*kappa*(1+PAD);
    D bdelta=max(delta(A.l.du,A.h.du),delta(B.l.du,B.h.du));
    D eu=positive(xu+dx*max(bdelta,(1-V)*bdelta)/2)+PAD;
    D ez=a?positive(max(delta(A.l.dz,B.l.dz),delta(A.h.dz,B.h.dz)))
                       *(D(b-a)/a)*.5L*(1+PAD)
          :2*B.h.mu0/A.l.low[1]*(1+PAD);
    D E=(eu+ez)*(1+PAD)+PAD;
    int lo=251,hi=2623;
    while(lo+1<hi){int mid=(lo+hi)/2;if(top[mid]>=a)lo=mid;else hi=mid;}
    D minv=250.L/lo-1e-12L;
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
            if(a>=72*T && b-a>200000 &&
                (D(b-a)/T>sq(D(v.u-u.u)/S)*.04L||t.ez>0.05L*t.eu))splitU=false;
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
    LL end=(3*r+6)*S;
    if(k<=M)throw std::logic_error("insufficient derivatives");
    LL a=max(S,k*S/19);
    auto cover=[&](LL b,LL hi){
        if(b>a){
            Row u(a),v(b);
            solve(u,v,{{0,hi}});
            a=b;
        }
    };
    cover(end,TOP);
}
int main(int argc,char**argv){
    init();
    for(int p=251;p<=2622;++p){
        if(!(std::cin>>top[p]))return 2;
        if(top[p]>97*T||top[p]<72*T||(p>251&&top[p]>=top[p-1]))return 3;
    }
    TOP=top[251];
    int low=argc>=3?std::atoi(argv[1]):12;
    int high=argc>=3?std::atoi(argv[2]):95;
    int d=argc==4?std::atoi(argv[3]):0;
    if(low<12||high>95||high<low||d<0||d>4)return 2;
    for(int i=low;i<=high;++i){
        neval=nrow=nleaf=0;
        for(int t=1;t<=4;++t)if(!d||t==d)run(i,t);
        std::cout<<"k "<<k<<" rows "<<nrow<<" eval "<<neval<<" leaves "<<nleaf<<std::endl;
    }
}
