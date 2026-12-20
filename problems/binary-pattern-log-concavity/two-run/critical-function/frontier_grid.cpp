// k=115..239 on the extended activity strip, outside the local length band.
#define FRONTIER_EMBED
#include "envelope_grid.cpp"
#undef FRONTIER_EMBED
void run_outer(int kval,int dir){
    k=kval;d=dir;
    r=k+(d==-1);s=r+d;j=k+!(k%2);
    LL end=(5*r+8)*S/2;
    auto scan=[&](LL a,LL last){
        while(a<last){
            LL b=min(a*2,last);
            Row u(a),v(b);
            solve(u,v,{{561*S/8,583*S/8}});
            a=b;
        }
    };
    scan(S,3*k*S/16);
    scan(31*k*S/128,end);
}
int main(int argc,char**argv){
    static_assert(std::numeric_limits<D>::is_iec559 && std::numeric_limits<D>::digits>=64 && std::numeric_limits<D>::max_exponent>=16384,"80-bit extended precision or better");
    if(std::fegetround()!=FE_TONEAREST)return 2;
    volatile D one=1,small=0x1p-63L;
    if((one+small)-one!=small)return 3;
    for(int i=0;i<=2*MAXU;++i){
        bin[i][0]=1;
        for(int j=1;j<=min(i,LIMIT+3);++j)
            bin[i][j]=bin[i-1][j-1]+bin[i-1][j];
    }
    int a=argc>=2?std::atoi(argv[1]):115;
    int b=argc>=3?std::atoi(argv[2]):a;
    if(a<115 || a>b || b>239)return 2;
    for(int i=a;i<=b;++i){
        neval=nleaf=nrow=0;
        for(int t=-1;t<=1;++t)run_outer(i,t);
        std::cout<<"k "<<i<<" rows "<<nrow<<" eval "<<neval<<" leaves "<<nleaf<<std::endl;
    }
}
