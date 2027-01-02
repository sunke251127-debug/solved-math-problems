// Finite lattice comparison, 114 <= k <= 239, 70.125 <= lambda <= 73.
// Use the full inverse-length interval independently of the lambda coordinate.
#define FRONTIER_EMBED
#include "discrete_grid.cpp"
#undef FRONTIER_EMBED
void outer(int kval,int d){
    k=kval;dir=d;
    r=k+(dir==1);s=k+(dir==4);ep=dir<=2;j=k+!(k%2);
    auto cover=[&](LL a,LL b){
        Row u(a),v(b);
        solve(u,v,{{561*T/8,73*T}});
    };
    cover(k*S/100,3*k*S/16);
    cover(31*k*S/128,(5*r+8)*S/2);
}
int main(int argc,char**argv){
    init();
    if(argc!=3)return 2;
    int a=std::atoi(argv[1]),b=std::atoi(argv[2]);
    if(a<114||a>b||b>239)return 2;
    for(int w=a;w<=b;++w){
        neval=nrow=nleaf=0;
        for(int d=1;d<=4;++d)outer(w,d);
        std::cout<<"k "<<w<<" rows "<<nrow<<" eval "<<neval<<" leaves "<<nleaf<<std::endl;
    }
}
