// After the two contacts, compare with D_min(k,115) up to 400.
#define FRONTIER_EMBED
#define RECOVERY_GRID
#include "discrete_grid.cpp"
#undef FRONTIER_EMBED
#undef RECOVERY_GRID
int main(int argc,char**argv){
    init();
    if(argc!=3)return 2;
    int a=std::atoi(argv[1]),b=std::atoi(argv[2]);
    if(a<5||a>b||b>239)return 2;
    for(int w=a;w<=b;++w){
        neval=nrow=nleaf=0;
        for(int d=1;d<=4;++d){
            k=w;dir=d;
            r=k+(dir==1);s=k+(dir==4);ep=dir<=2;j=min(115,k+!(k%2));
            Row low(max(S,k*S/100)),high((3*r+4)*S);
            solve(low,high,{{200*T,400*T}});
        }
        std::cout<<"k "<<w<<" rows "<<nrow<<" eval "<<neval<<" leaves "<<nleaf<<std::endl;
    }
}
