// Lattice derivatives and dyadic trial lengths for a single cutoff.
// Diagnostic integers use outward rounding. No fit is assumed to be accurate.
#include <string>
#define SINGLE_LOCAL
#include "effective_local.cpp"
namespace trial {
using namespace local;
long long lower(D x,D h){return (long long)floor(x*h)-1;}
long long upper(D x,D h){return (long long)ceil(x*h)+1;}
void shape(int k,int m,int n){
    D z=D(m+n)/16,w=D(n-m)/16;
    info={};
    int j0=3*k/4,j1=(15*k+15)/16;
    for(int j=j0;j<j1;++j)box(k,1,D(2*j+1)/8,.125L,z,w);
    auto b=info.b;
    cout<<"S "<<k<<" "<<m<<" "<<n<<" "<<info.count<<" "<<info.num<<" "
        <<lower(b.ld,1e10L)<<" "<<upper(b.ud,1e10L)<<" "
        <<lower(b.lc,1e4L)<<" "<<upper(b.uc,1e4L)<<" "
        <<lower(b.dv,1e5L)<<" "<<upper(b.uv,1e5L)<<"\n";
}
void probe(int k,int m,int n){
    D z=D(m+n)/16,w=D(n-m)/16;
    D t=(z-120)/(z+120);
    D u=k*(.20592788L+t*(-.02580651L+t*(.0029785L+t*(-.00920138L+t*.00214188L))))+
        (1-D(k)/115)*(.10303551L+t*(-.09706868L+t*(.01356643L+t*(-.03407407L+t*.04073639L))));
    int a0=2*int(u*512)+1;
    D x=D(a0)/1024,a=1.L/4096;
    try{
        auto b=one(k,1,x,a,z,w);
        D g=diag[10],err=diag[11];check(err<2e-11L);
        D error=2*(k+1)*err+1e-13L;
        cout<<"T "<<k<<" "<<m<<" "<<n<<" "<<a0<<" "
            <<lower(g-error,1e11L)<<" "<<upper(g+error,1e11L)<<" "
            <<lower(b.ld,1e10L)<<" "<<upper(b.ud,1e10L)<<" "
            <<lower(b.dv,1e6L)<<" "<<upper(b.uv,1e6L)<<" "
            <<upper(k*b.gu,1e9L)<<"\n";
    }catch(Split&){debug(k,1,x,a,z,w);}
}
void point(int k,long long u,long long y,int dir){
    D x=ldexp(round(ldexp(D(u)/100000000,32)),-32);
    D w=k<96?1.L/32:1.L/64;
    D z=ldexp(round(ldexp(D(y)/1000000000,32)),-32)+dir*w/2;
    D a=1.L/131072;
    assert(abs(1e8L*x-u)<1&&abs(1e9L*(z-dir*w/2)-y)<1);
    try{
        auto b=one(k,1,x,a,z,w);
        cout<<"P "<<k<<" "<<dir<<" "<<lower(b.ld,1e10L)<<" "<<upper(b.ud,1e10L)
            <<" "<<lower(b.dv,1e6L)<<" "<<upper(b.uv,1e6L)<<" "<<upper(k*b.gu,1e10L)<<endl;
    }catch(Split&){debug(k,1,x,a,z,w);}
}
void run_trial(int k){
#ifdef TWO_INTERVAL
    constexpr int begin=198*8,end=225*8;
    for(int m=begin;m<end;m+=32)shape(k,m,min(m+32,end));
    for(int m=begin;m<end;m+=4)probe(k,m,m+4);
#else
    for(int m=561,n;m<1600;m=n){
        n=m==561?584:min(1600,m+32);
        shape(k,m,n);
    }
    for(int m=561,n;m<1600;m=n){
        n=m==561?562:(m==562?564:m+4);
        probe(k,m,n);
    }
#endif
}
}
int main(int argc,char**argv){
    static_assert(numeric_limits<long double>::is_iec559 && numeric_limits<long double>::digits>=64 && numeric_limits<long double>::max_exponent>=16384);
    if(std::fegetround()!=FE_TONEAREST)return 2;
    local::init();
#ifdef TWO_INTERVAL
    if(argc!=3||atoi(argv[1])<116)return 2;
#endif
    if(argc==2&&std::string(argv[1])=="points"){
        int k;long long x,y,u,v;
        while(cin>>k>>x>>y>>u>>v){
            if(k<88||k>115)return 2;
            trial::point(k,x,y,1);trial::point(k,u,v,-1);
        }
        return 0;
    }
    if(argc==1){
        int k,m,n;
        while(cin>>k>>m>>n){
            if(k<86||k>383||m<561||m>=n||n>1600||n-m>32)return 2;
            trial::probe(k,m,n);
        }
        return 0;
    }
    if(argc!=3)return 2;
    int a=atoi(argv[1]),b=atoi(argv[2]);
    if(a<86||a>b||b>123)return 2;
    for(int k=a;k<=b;k++)trial::run_trial(k);
}
