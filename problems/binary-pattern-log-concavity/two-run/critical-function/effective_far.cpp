// Enlarge the activity strip, keeping the contact interval separate.
#define FRONTIER_EMBED
#include "discrete_high.cpp"
#undef FRONTIER_EMBED
int main(int argc,char**argv){
    static_assert(std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits==53,"IEEE binary64");
    if(std::fegetround()!=FE_TONEAREST||argc!=3)return 2;
    int a=std::atoi(argv[1]),b=std::atoi(argv[2]);
    if(a<0||a>=b||b>48*64||(a<800&&b>736))return 2;
    I z={70.125,73};
    for(int j=a;j<b;++j){
        I t={j?double(j)/64.:lo(.4),double(j+1)/64.};
        if(!j){t.h=1;j=63;}
        box(t,z);
    }
    ny=72;nv=108;nq=2;
    double v=value({48,200},z,true);if(!(v>0))return 1;
    std::cout<<"PASS "<<a<<" "<<b<<" leaves "<<leaves<<" far "<<v<<std::endl;
}
