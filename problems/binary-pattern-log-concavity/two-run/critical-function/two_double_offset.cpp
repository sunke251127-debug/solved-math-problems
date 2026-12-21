#define TIP_BODY
#include "window_high.cpp"
#undef TIP_BODY
// Offset recurrence of the two-step row, 20-support.md.
namespace two {
static int pass,attempt;
static double worst;
constexpr int L=39;
double test(I v,I e,I E,int top,bool show=false){
    ++attempt;
    double val=1;
    I at[4],d[4][L+1];
    at[0]=E;
    for(int h=1;h<4;h++)at[h]=at[h-1]*(1-e)/(1+e);
    I e2=sq(e);
    for(int o:{-1,1}){
      for(int h=0;h<4;h++){
        int i=h-2;
        I z=(i%2?-o:o)*at[h];
        d[h][0]=1+z;
        d[h][1]=16*e*((1+(i+1)*v)*(1-z)-e*v*d[h][0]);
        for(int j=0;j<top+1;++j){
            I a=(1+v*(i-j))*(1+v*(i+j+2));
            d[h][j+2]=e2*(256*a*d[h][j]-16*v*((j+1)*(2*j+3))*d[h][j+1])/((j+1)*(j+2));
        }
      }
      for(int a=-1;a<=1;++a){
        I B[3][2][L+1];
        for(int t=0;t<3;t++){
            int i=t-1;
            I g[L+1];g[0]=1;
            for(int j=1;j<=top+2;j++)g[j]=16*g[j-1]*(1+v*(a+i+j))/j;
            for(int j=0;j<=top+2;j++){
                for(int k=0;k<=j;k++){
                    B[t][1][j]=B[t][1][j]+d[i+2][k]*g[j-k];
                    B[t][0][j]=B[t][0][j]+d[i+1][k]*g[j-k];
                }
            }
        }
        for(int l=2;l<=top;l++)for(int f=0;f<=1;f++){
           if(!f&&a==-1)continue;
           if(f&&a==1)continue;
           // mixed mark f=1: C_{r+i} uses l-1-2i, C_{r+i-1} uses l-2i
           I b[3][2];
           for(int t=0;t<3;t++)for(int h=0;h<=1;h++){
             int j=l-2*(t-1)-h*f;
             b[t][h]=j<0?I(0):B[t][h][j];
           }
           for(int q=1-f;q<=1;q++)for(int j=q;j<=1;j++){
               if(b[1][q].l<=0||b[1][j].l<=0)return -1;
               I rr=(b[0][q]*b[2][j]+b[0][j]*b[2][q])/(2*b[1][q]*b[1][j]);
               double w=(1-(1+I(1)/191)*rr).l;
               if(w<=0&&show)std::cerr<<o<<" "<<a<<" "<<l<<" "<<f<<" "<<q<<" "<<j<<" "<<w<<std::endl;
               val=min(val,w);
           }
        }
      }
    }
    return val;
}
void cover(I v,I e,I E,int top,int depth=0){
    double a=(v.h-v.l)*240,b=(e.h-e.l)*5,c=(E.h-E.l)*10;
    double z=test(v,e,E,top);
    if(z>0){worst=min(worst,z);++pass;return;}
    if(depth>46){
       std::cerr<<"FAIL "<<v.l<<" "<<e.l<<" "<<E.l<<" "<<top<<" "<<z<<" passes "<<pass<<std::endl;
       test(v,e,E,top,true);exit(2);
    }
    I *p=a>=max(b,c)?&v:(b>=c?&e:&E);
    double hi=p->h,m=(p->l+hi)*.5;
    p->h=m;cover(v,e,E,top,depth+1);p->h=hi;p->l=m;cover(v,e,E,top,depth+1);
}
void go(int top){
    pass=attempt=0;worst=1;
    I v(0,(I(1)/192).h);
    if(top==19)cover(v,I(0,hi(.07)),I(0,hi(.04)),top);
    else cover(v,I(lo(.07),1),I(0,hi(1e-11)),top);
    std::cout<<"PASS l<="<<top<<" leaves "<<pass<<" attempts "<<attempt<<" margin "<<worst<<std::endl;
}
}
int main(){
    static_assert(std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits==53);
    if(std::fegetround()!=FE_TONEAREST)return 3;
    std::feclearexcept(FE_ALL_EXCEPT);
    two::go(19);two::go(35);
    if(std::fetestexcept(FE_INVALID|FE_OVERFLOW|FE_DIVBYZERO))return 4;
}
