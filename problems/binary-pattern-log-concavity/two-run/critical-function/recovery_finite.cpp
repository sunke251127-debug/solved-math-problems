// Positivity for all activities after translating lambda by 400.
// Combine lattice smoothing with interpolation of the positive products.
#define FRONTIER_EMBED
#include "discrete_grid.cpp"
#undef FRONTIER_EMBED
#include <iomanip>
#include <string>
#include <cassert>
namespace tail {
#ifdef TWO_INTERVAL
constexpr int reference_cap=123;
#else
constexpr int reference_cap=115;
#endif
constexpr D eps1=1e-11L;
constexpr int MAX=390,E=3;
constexpr LL B=1LL<<20;
D times(D x,int n){
    D q=1;
    for(;n;n>>=1){
        if(n&1)q*=x;
        if(n>1)x*=x;
    }
    return q;
}
struct Poly{
    int n=-1;
    D c[MAX]={};
    void add(int i,D t){n=max(n,i);c[i]+=t;}
    void prod(const Poly& p,const Poly& q){
        n=max(n,p.n+q.n);
        for(int i=0;i<=p.n;++i){
            D a=p.c[i];
            for(int j=0;j<=q.n;++j)c[i+j]+=a*q.c[j];
        }
    }
    void shift(){
        // p(400(1+y))
        D w=1;
        for(int i=0;i<=n;++i){
            D a=c[i]*w;
            for(int j=0;j<i;j++)c[j]+=a*bin[i][j];
            c[i]=a;w*=400;
        }
    }
};
struct Jet{Poly p[E+1];};
void combine(Jet& r,const Jet& a,const Jet& b,const Poly& v){
    for(int h=0;h<=E;h++){
        Poly w;
        for(int j=0;j<=h;j++)w.prod(a.p[j],b.p[h-j]);
        r.p[h].prod(w,v);
    }
}
struct Target{Poly left,right;
    void init(int j){
        left={};right={};
        Poly m;
        for(int i=0;i<=j/2;i++)m.add(i,bin[j-i][i]);
        right.prod(m,m);left=right;
        for(int i=0;i<=left.n;i++)left.c[i]*=1-D(j+1)/(j+2)/(k+1);
        left.add(j,D(j+1)*(j+1)/(j+2)/(k+1));
        left.shift();right.shift();
    }
} goal;
int cap,last;bool thin;
D coef[3][G],stub[3];
LL spacing(){
    return k<=20?B/64:B/8;
}
D extra(int j,int d,int q,D lower){
    // Factor in the upper envelope for the shifted singleton row.
    D a=max(0.L,-D(j))*V/lower;
    D b=max(0.L,.5L-j)*V/lower;
    assert(a*d<.1L&&b*d<.1L);
    return 1/(1-a*d)+(ep&&q?V*(1+d/lower)/(1-b*d):0);
}
void prepare(int m,bool t){
    cap=m;thin=t;
    last=2*min(m,r/2)+j-(m<=r/2?2:0);
    for(int h=0;h<3;h++){
        int i=r-1+h,l=s-1+h;
        stub[h]=0;
        for(int g=0;g<=min(m,i/2);g++){
            int q=i-2*g,d=q+l;
            D c=bin[i-g][g];
            D y=D(spacing())/B;
            if(thin&&g==m){
                if(h!=1){
                    D a=y+2*V;
                    D z=c;
                    for(int u=1;u<d;u++)z=z*a/u;
                    stub[h]=z*(a/d+(ep&&q?V:0));
                }
                coef[h][g]=0;continue;
            }
            D x=g==m?y:m-g-1.L/512;
            if(h!=1)c*=extra(m-g+h-1,d,q,x);
            else{
                D w=D(d-2)*(r+s-2*m-1)*V/(2*x);
                assert(w<5);
                D err=(d+1)*V*V/24*d*(d-1)/(x*x)*times(1/(1-w/16),16);
                c*=1-d*(m-g)*V/x-err;
                assert(c>0);
            }
            coef[h][g]=c;
        }
    }
}
long long ncalls,nsplit;
int bigI;D maxloss;
struct End{
    LL x;
    Jet a,b;
    explicit End(LL t):x(t){
        ++ncalls;
        int Q=t/B;
        D c=D(t%B)/B;
        D b0[500]={};b0[0]=1;
        Jet base[3];
        for(int h=0;h<3;h++)if(thin&&stub[h])base[h].p[0].add(cap,stub[h]);
        for(int n=0;n<=r+s+2;n++){
            if(n){
                D u=1/D(n);
                for(int i=min(n,Q);i>0;i--)
                   b0[i]=((i+c)*b0[i]+(n+1-i-c)*b0[i-1])*u;
                b0[0]=b0[0]*c*u;
            }
            for(int h=0;h<3;h++){
                int i=r-1+h,l=s-1+h;
                int v=i+l-n;
                for(int d=v&1;d<=min(v,E);d+=2){
                    int g=(v-d)/2;
                    if(g>cap||g>Q||2*g>i||(g==cap&&thin))continue;
                    D f=0;
                    for(int w=0;w<=min(n,Q-g);w++)
                        f+=b0[w]*bin[Q-g-w+l-d][l-d];
                    base[h].p[d].add(g,coef[h][g]*f/(d<2?1:d==2?2:6));
                }
            }
        }
        for(auto &p:base)for(auto &v:p.p)v.shift();
        combine(a,base[1],base[1],goal.left);
        combine(b,base[0],base[2],goal.right);
        assert(a.p[0].n>=last);
    }
};
D stat[10];
int test(const End& l,const End& u){
    D f=D(u.x-l.x)/B;
    // Degree 5: lower at 0 (x4), 1 (x2); upper at 0 (x3), 1 (x3).
    for(int i=0;i<=last;i++){
        D a=l.a.p[0].c[i],b=u.b.p[0].c[i],x=u.a.p[0].c[i],y=l.b.p[0].c[i];
        if(!(a>0 && x>0 && y>=0 && b>=0 && x<1e2000L && b<1e2000L))throw std::logic_error("range");
        if(a>b*(1+eps1))continue;
        D left=a-y,right=x-b;
        if(left<=eps1*a||right<=eps1*x){
            if(max(y/a,b/x)>maxloss){maxloss=max(y/a,b/x);bigI=i;}
            stat[0]=y/a;stat[1]=b/x;
            return i;
        }
        D p=f*l.a.p[1].c[i],q=f*l.b.p[1].c[i];
        D c=f*u.a.p[1].c[i],d=f*u.b.p[1].c[i];
        D g=f*f*l.a.p[2].c[i],h=f*f*l.b.p[2].c[i];
        D j=f*f*u.b.p[2].c[i];
        D m=f*f*f*l.a.p[3].c[i];
        D w=p-q,z=g-h;
        if(left+w/5<=eps1*(a+p+q)||left+2*w/5+z/10<=eps1*(a+p+q+g+h))return i;
        if(right-(c-d)/5<=eps1*(x+c+d))return i;
        D A=a+3*p/5+3*g/10+m/10;
        if(A-b+2*d/5-j/10<=eps1*(A+b+d+j))return i;
    }
    return -1;
}
void solve1(const End& l,const End& u){
    int index=test(l,u);
    if(index<0)return;
    if(u.x-l.x<=1){
        std::cerr<<std::setprecision(14)<<"FAIL k dir cap thin x idx "<<k<<" "<<dir<<" "<<cap<<" "<<thin<<" "<<D(l.x)/B<<" "<<index<<" "<<stat[0]<<" "<<stat[1]<<std::endl;
        std::exit(1);
    }
    ++nsplit;
    End c((l.x+u.x)/2);
    solve1(l,c);solve1(c,u);
}
void cover(int w,int which){
    k=w;dir=which;r=k+(dir==1);s=k+(dir==4);ep=dir<=2;j=min(reference_cap,k+!(k%2));
    goal.init(j);
    int g0=(r+1)/2;
    for(int m=1;m<=g0;m++){
        auto run=[&](LL x,LL y,bool t){
            prepare(m,t);
            End l(x),h(y);solve1(l,h);
        };
        run(m*B-B/512,m*B+spacing(),true);
        run(m*B+spacing(),m==g0?(3*r+4)*B:(m+1)*B,false);
    }
}
}
int main(int argc,char**argv){
    init();if(argc<3||argc>4)return 2;
    int a=atoi(argv[1]),b=atoi(argv[2]),h=argc==4?atoi(argv[3]):0;
    if(a<(tail::reference_cap==123?116:7)||a>b||b>239||h<0||h>4)return 2;
    for(int i=a;i<=b;i++){
        tail::ncalls=tail::nsplit=0;
        for(int j=1;j<=4;j++)if(!h||h==j)tail::cover(i,j);
        std::cout<<"k "<<i<<" calls "<<tail::ncalls<<" splits "<<tail::nsplit<<std::endl;
    }
}
