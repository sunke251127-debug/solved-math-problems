// 11-integral-low.md: short strings, p >= 55, 34 <= k <= 87.
// Bound the two neighboring rows by a polynomial trial multiplier.
#include <cfenv>
#ifdef __FAST_MATH__
#error Strict floating-point evaluation required.
#endif
#include <array>
#include <cassert>
#include <algorithm>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <iomanip>
#include <limits>
using std::min; using std::max; using std::abs;
namespace lp {
using D=long double;
int shift=0;
// Weights of Z, X and Y are 1, A and B. S and Q bound the row and trial degrees.
constexpr int S=26,A=2,B=3,Q=5,F=S+2*Q;
#ifdef FIXED_REFERENCE_87
// 14-low.md, k=88..123 and v<=1/200.
constexpr int first=88,last=123,maxL=62,maxZ=104;
constexpr D V=21.L/4096;
#else
constexpr int first=34,last=87,maxL=44,maxZ=103;
constexpr D V=19.L/1024;
#endif
constexpr D tiny=1e-15L, pad=1e-11L;
struct Split{};
inline void check(bool x){if(!x)throw Split{};}
D power(D t,int n){
    D x=1;
    for(;n;n>>=1,t*=t)if(n&1)x*=t;
    return x;
}
D expup(D x){
    check(x<100);
    return power(1/(1-x/1024),1024);
}
template<int N>struct Poly{
    D c[N+1][N/A+1][N/B+1]={};
    D C()const{return c[0][0][0];}
    D norm()const{
        D r=0;
        for(int h=0;h<=N;h++)for(int i=0;h+i*A<=N;i++)for(int j=0;h+i*A+j*B<=N;j++)
            r+=abs(c[h][i][j]);
        return r;
    }
    // Bernstein in Z, with lower bounds in X and Y on each coefficient.
    D bern()const{
        D ans=1e4900L;
        for(int k=0;k<=N;k++){
            D r=0;
            for(int i=N/A;i>=0;i--){
                D v=0;
                for(int j=(N-i*A)/B;j>=0;j--){
                    D u=0,q=1;
                    for(int h=0;h<=min(k,N-i*A-j*B);h++){
                        u+=q*c[h][i][j];
                        if(h<N)q*=D(k-h)/(N-h);
                    }
                    v=u+min(D(0),v);
                }
                r=v+min(D(0),r);
            }
            ans=min(ans,r);
        }
        return ans;
    }
    D lower()const{
        D r=0;
        for(int h=N;h>=0;h--){
            D x=0;
            for(int i=(N-h)/A;i>=0;i--){
                D y=0;
                for(int j=(N-h-i*A)/B;j>=0;j--)y=c[h][i][j]+min(D(0),y);
                x=y+min(D(0),x);
            }
            r=x+min(D(0),r);
        }
        return r;
    }
};
template<int K,int L,int N>void addprod(Poly<N>&p,const Poly<K>&q,const Poly<L>&r,D scale){
    for(int h=0;h<=min(K,N);h++)for(int i=0;h+i*A<=min(K,N);i++)for(int j=0;h+i*A+j*B<=min(K,N);j++){
        D u=scale*q.c[h][i][j];
        if(u==0)continue;
        int m=min(L,N-h-i*A-j*B);
        for(int k=0;k<=m;k++)for(int l=0;k+l*A<=m;l++){
            D* target=p.c[h+k][i+l]+j;
            const D* source=r.c[k][l];
            for(int a=0;k+l*A+a*B<=m;a++)target[a]+=u*source[a];
        }
    }
}
// Coefficients of the products of the paired linear factors in Z.
D table[3][2][last/2+2][S+1];
void initialize_table(int r,int d0,int ep){
    for(int d=-1;d<=1;d++){
        for(int u=0;u<=ep;u++){
            for(int g=0;g<=(r+d-u)/2;g++){
                int n=d0+2*d-2*g-u;
                D b=g+u/2.L-d-shift;
                D* elem=table[1+d][u][g];
                std::fill(elem,elem+S+1,0.L);elem[0]=1;
                for(int i=1;i<=n/2;i++){
                    D dist=i-((n%2)?0:.5L);
                    for(int j=min(S,2*i);j>=1;j--)
                        elem[j]+=2*b*elem[j-1]+(j>=2?(b*b-dist*dist)*elem[j-2]:0);
                }
                if(n%2)for(int j=S;j>=1;j--)elem[j]+=b*elem[j-1];
            }
        }
    }
}
// Normalization: exact row divided by p^L x^L / L! (x is the lower endpoint).
struct Row{
    Poly<S> v;
    D lost=0, weight=0;
    Row(int r,int d0,int ep,int d,D x,D a,D z,D w){
        int L=d0+2*d;
        for(int u=0;u<=ep;u++){
            int m=r+d-u;
            D scale=u?D(L)*V/x:1;
            for(int g=0;g<=m/2&&g<=x+a+1;g++){
                int n=L-2*g-u;
                D b=g+u/2.L-d-shift;
                D yz[S/B+1]={1};
                const D* elem=table[1+d][u][g];
                for(int j=1;j<=min(g,S/B);j++)yz[j]=yz[j-1]*(g-j+1)*w/(j*z);
                D c=scale, q=power(1+w/z,g);
                for(int l=0;l<=m-2*g&&l+g<=x+a+1;l++){
                    // AM-GM bounds a whole summand, including support knots.
                    D s=x-g-l, top=s+a+max(b,0.L)*V;
                    if(top<=0)break;
                    D mass=c*q*power(top/x,n);
                    if(mass<1e-18L*max(1.L,weight) || s<=max(0.L,(D(n-1)/2-b)*V)){
                        lost+=mass;
                    }else{
                        // exp(s1*t+s2*t^2+s3*t^3) dominates the coefficients.
                        D s1=n*abs(b)*V/s;
                        D s2=n*a/s+D(n)*(n*n-1)/24*(V/s)*(V/s);
                        D s3=g*w/z;
                        int cap=S-u;
                        D rho=(s1+2*s2+3*s3)/(cap+4);
                        if(rho>.85L)lost+=mass;
                        else{
                            D el[S+4]={1};
                            for(int j=1;j<=cap+3;j++)
                                el[j]=(s1*el[j-1]+(j>=2?2*s2*el[j-2]:0)+(j>=3?3*s3*el[j-3]:0))/j;
                            D base=c*power(s/x,n);
                            D tail=base*(el[cap+1]+el[cap+2]+el[cap+3])/(1-rho);
                            if(tail>mass)lost+=mass;
                            else{
                                lost+=tail;
                                weight+=base*expup(s1+s2+s3);
                                D v0=(l&1)?-base:base;
                                for(int h=0;h<=min(n,cap);h++){
                                    D u0=v0*elem[h];
                                    for(int i=0;i<=n-h&&h+A*i<=cap;i++){
                                        D* p=v.c[h+u][i];
                                        for(int j=0;j<=g&&h+A*i+B*j<=cap;j++)p[j]+=u0*yz[j];
                                        u0*=D(n-h-i)*a/(s*(i+1));
                                    }
                                    v0*=V/s;
                                }
                            }
                        }
                    }
                    c*=D(m-2*g-l)/(l+1);
                }
                scale*=D(m-2*g)*(m-2*g-1)*n*(n-1)*z/((g+1)*(m-g)*x*x);
            }
        }
        lost=(1+pad)*(lost+pad*weight)+tiny;
        check(v.C()>1e-6L && weight<1e120L && lost<v.C());
    }
};
D verify(int k,int m,int ep,D x,D a,D z,D w,bool verbose=false){
    check(x>=3&&x+a<=maxL&&z>=12&&z+w<=maxZ&&a>0&&a<=4&&w>0&&w<=8);
    int r=k+(m==0), n=2*r+m-1;
    Row minus(r,n,ep,-1,x,a,z,w), main(r,n,ep,0,x,a,z,w), plus(r,n,ep,1,x,a,z,w);
    D c=D(n)*(n-1)/((n+1)*(n+2));
    // The trial coefficients are free. Only the final polynomial test is used.
    Poly<Q> trial;
    trial.c[0][0][0]=std::sqrt(c*plus.v.C()/minus.v.C());
    check(trial.C()>1e-6L&&trial.C()<10);
    for(int h=0;h<=Q;h++)for(int i=0;h+A*i<=Q;i++)for(int j=0;h+A*i+B*j<=Q;j++){
        if(h+i+j==0)continue;
        D r=c*plus.v.c[h][i][j];
        for(int u=0;u<=h;u++)for(int v=0;v<=i;v++)for(int l=0;l<=j;l++)
            for(int s=0;s<=h-u;s++)for(int a=0;a<=i-v;a++)for(int b=0;b<=j-l;b++)
                r-=trial.c[u][v][l]*trial.c[s][a][b]*minus.v.c[h-u-s][i-v-a][j-l-b];
        D t=r/(2*trial.C()*minus.v.C());
        check(abs(t)<10);
        trial.c[h][i][j]=abs(t)<1e-30L ? 0 : t;
    }
    // A tangent for the odd-column comparison, then a chord between square roots.
    D zc=z+w/2;
    int j=min(87,k+(k%2==0));
    D cp=1,c0=1,mp=0,m0=1;
    for(int i=2;i<=j;i++){
        D a=cp+c0*(i%2?1:1/zc);
        D b=mp+(m0+c0)*(i%2?1:1/zc);
        cp=c0;c0=a;mp=m0;m0=b;
    }
    D Qj=D(j+1)/(j+2),T=Qj*(j+1)*zc/(c0*c0),O=Qj-T;
    D y=T*m0/c0*w/(2*zc);
    D left=1-(O+y)/(k+1),right=1-(O-y)/(k+1);
    D safety=1e-12L*(1+abs(T)+abs(y));
    check(left>2*safety && right>2*safety);
    D J0=std::sqrt(left-2*safety),J1=std::sqrt(right-2*safety);
    check(J0>0&&J1>0&&J0*J0<left-safety&&J1*J1<right-safety);
    check(J0<2*J1&&J1<2*J0);
    Poly<B> J;
    J.c[0][0][0]=J0;J.c[0][0][1]=J1-J0;
    Poly<2*Q> tsq;
    addprod(tsq,trial,trial,1);
    Poly<Q+B> jt;
    addprod(jt,trial,J,2);
    // 2 J T B0 - T^2 Bminus - c Bplus. No truncation in these products.
    Poly<F> residual;
    addprod(residual,jt,main.v,1);
    addprod(residual,tsq,minus.v,-1);
    for(int h=0;h<=S;h++)for(int i=0;h+A*i<=S;i++)for(int j=0;h+A*i+B*j<=S;j++)
        residual.c[h][i][j]-=c*plus.v.c[h][i][j];
    D u=trial.norm(),v=J.norm();
    D error=2*u*v*main.lost+u*u*minus.lost+plus.lost
            +pad*(2*u*v*main.weight+u*u*minus.weight+plus.weight)+tiny;
    check(u<10&&v<10&&std::isfinite(error));
    D lo=residual.lower(),fac=(k+1)/main.v.C();
    if(lo<=2*error&&2*error<residual.C())lo=max(lo,residual.bern());
    D nominal=(k+1)*(1-c*minus.v.C()/main.v.C()*plus.v.C()/main.v.C());
    if(verbose)std::cerr<<std::setprecision(10)<<" x "<<x<<" a "<<a<<" z "<<z<<" w "<<w<<" k "<<k<<" G "<<nominal<<" O "<<O<<" mass "<<main.v.C()<<" ratio "<<main.weight/main.v.C()<<" R0 "<<residual.C()*fac<<" lower "<<lo*fac<<" err "<<error*fac<<"\n";
    check(std::isfinite(lo));
    return (lo-(1+pad)*error)*fac;
}
long long leaves=0, attempts=0;
D best=1;
void cover(int k,int m,int ep,D x,D a,D z,D w,int depth=0){
    D score=-999;
    ++attempts;
    try{score=verify(k,m,ep,x,a,z,w);}
    catch(Split&){}
    if(score>0){leaves++;best=min(best,score);return;}
    if(depth>=24){
        std::cerr<<"UNRESOLVED "<<k<<" "<<m<<" "<<ep<<" "<<x<<" "<<a<<" "<<z<<" "<<w<<" score "<<score<<"\n";
        try{verify(k,m,ep,x,a,z,w,true);}catch(Split&){}
        exit(2);
    }
    if(a*45>w){
        cover(k,m,ep,x,a/2,z,w,depth+1);
        cover(k,m,ep,x+a/2,a/2,z,w,depth+1);
    }else{
        cover(k,m,ep,x,a,z,w/2,depth+1);
        cover(k,m,ep,x,a,z+w/2,w/2,depth+1);
    }
}
}
int main(int argc,char**argv){
    using namespace lp;
    static_assert(std::numeric_limits<D>::is_iec559 &&
                  std::numeric_limits<D>::digits>=64 &&
                  std::numeric_limits<D>::digits<=113 &&
                  std::numeric_limits<D>::max_exponent>=16384 &&
                  std::numeric_limits<D>::min_exponent<=-16381);
    if(argc!=6||std::fegetround()!=FE_TONEAREST)return 3;
    int k=std::atoi(argv[1]),m=std::atoi(argv[2]),ep=std::atoi(argv[3]),r=k+(m==0);
    int l=std::atoi(argv[4]),w=std::atoi(argv[5])-l;
    if(k<first||k>last||l<12||l+w>maxZ||w<1)return 3;
    if(!((m==0&&ep==1)||(m==1&&(ep==0||ep==1))||(m==2&&ep==0)))return 3;
    if(std::feclearexcept(FE_ALL_EXCEPT)!=0)return 3;
    for(int j=3;j<16;j++){
        shift=max(0,(j-5)*r/32);
        initialize_table(r,2*r+m-1,ep);
        D base=D(j*r)/32,top=min(D(r)/2,D((j+1)*r)/32+shift*V);
        for(int i=0;i<w;i+=8)cover(k,m,ep,base,top-base,l+i,min(8,w-i));
    }
    if(std::fetestexcept(FE_OVERFLOW|FE_UNDERFLOW|FE_INVALID|FE_DIVBYZERO))return 4;
    std::cout<<std::setprecision(9)<<"PASS "<<k<<" "<<m<<" "<<ep<<" "<<l<<" "<<l+w<<" leaves "<<leaves<<" attempts "<<attempts<<" min "<<best<<std::endl;
}
