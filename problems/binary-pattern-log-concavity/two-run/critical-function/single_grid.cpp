// Certify the nonlocal finite columns at 70.125 <= lambda <= 200.
#define FRONTIER_EMBED
#define SINGLE_GRID
#include "discrete_grid.cpp"
#undef SINGLE_GRID
#undef FRONTIER_EMBED

D single_allow(D z){
    D h=(z-120)/(z+120);
    return
#ifdef TWO_ENTRY
        .00081L+
#endif
        (93055+h*(-21429+h*(4171+h*(-8118+h*3051))))/100000;
}
void outer(int kval,int d){
    k=kval;dir=d;
    r=k+(dir==1);s=k+(dir==4);ep=dir<=2;j=k+!(k%2);
    auto cover=[&](LL a,LL b){
        Row u(a),v(b);
        solve(u,v,{{561*T/8,200*T}});
    };
    LL a=max(S,k*S/100),b=(3*r+4)*S;
    if(d==1&&k>=86&&k<=123){
        cover(a,3*k*S/16);
        cover(15*k*S/64,b);
    }else cover(a,b);
}
int main(int argc,char**argv){
    init();
    if(argc!=3&&argc!=4)return 2;
    int a=std::atoi(argv[1]),b=std::atoi(argv[2]),m=argc==4?std::atoi(argv[3]):0;
#ifdef TWO_ENTRY
    if(a<116)return 2;
#endif
    if(a<5||a>b||b>239||m<0||m>4)return 2;
    for(int w=a;w<=b;++w){
        neval=nrow=nleaf=0;
        for(int d=1;d<=4;++d)if(!m||d==m)outer(w,d);
        std::cout<<"k "<<w<<" rows "<<nrow<<" eval "<<neval<<" leaves "<<nleaf<<std::endl;
    }
}
