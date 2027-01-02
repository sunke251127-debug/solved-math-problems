// Outer lengths for K=116..123. The inner band returns at or before 225.
#define FRONTIER_EMBED
#define SINGLE_GRID
#define RECOVERY_GRID
#include "discrete_grid.cpp"

D single_allow(D z){
    D h=(z-120)/(z+120);
    return (93055+h*(-21429+h*(4171+h*(-8118+h*3051))))/100000
            +(1570-3*(z-200))/2000000;
}
static void band(int w,int d){
    k=w;dir=d;r=k+(dir==1);s=k+(dir==4);ep=dir<=2;
    j=min(123,k+!(k%2));
    auto cover=[&](LL a,LL b,LL weight){
        Row u(a),v(b);
        solve(u,v,{{weight*T,400*T}});
    };
    LL a=k*S/100,b=(3*r+4)*S;
    if(d==1&&k<=123){
        LL left=3*k*S/16,right=15*k*S/64;
        cover(a,left,198);
        cover(right,b,198);
        cover(left,right,225);
    }else cover(a,b,198);
}
int main(int argc,char**argv){
    init();
    if(argc!=3)return 2;
    int a=std::atoi(argv[1]),b=std::atoi(argv[2]);
    if(a<116||a>b||b>239)return 2;
    for(int w=a;w<=b;++w){
        neval=nrow=nleaf=0;
        for(int d=1;d<=4;++d)band(w,d);
        std::cout<<"k "<<w<<" rows "<<nrow<<" eval "<<neval<<" leaves "<<nleaf<<std::endl;
    }
}
