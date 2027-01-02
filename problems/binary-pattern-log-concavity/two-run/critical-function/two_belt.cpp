// Higher tilt and a separated second root, see 23-belt.md.
#define SMALL_MODES
#include "two_outer.cpp"
static int mode=0;
static double call(int a,int b,I t,I e,int div=-1){
    Box box(a,b,t,e);
    Param p(t,e,box.v,1,0);

    I C=sq(p.g)/I(max(1e-42,(4*p.eta).l),max(1e-41,(4*p.eta).h));
    lamlo=max(.75*a*a,(C*(1-sq(I(e.h)))/sq(I(e.h))).l);
    zlo=(I(lamlo)*a*a).l;

    if(e.l>.0000001){
        I up=C*(1-sq(I(e.l)))/sq(I(e.l));
        if(up.h<lamlo||(up*b*b).h<zlo)return 100;
        if(mode==1 && up.h<1024)return 100;
    }
    lowr=max(192,int(min(1e8,(rt(I(lamlo))*(mode?I(2):I(6))).l)));
    if(e.h<=.07999)lowr=max(lowr,int(min(1e8,(39/I(e.h)).l)));
    target=mode?0:bound(min(1e25,zlo));
    if(div<0&&mode)div=lowr<800&&t.h>=14?16:lowr<2500?8:4;
    return test(box,div);
}
static void panel(int a,int b,I t,I e,int d=0){
    double z=-100;
    try{
        z=call(a,b,t,e);
        if(z==100){++skip;return;}
        if(z<=0&&d>14&&lowr<10000)z=call(a,b,t,e,64);
        if(z>0){++pass;worst=min(worst,z);return;}
    }catch(Split&){}
    if(d>=50){
        std::cerr<<std::setprecision(13)<<"ERR "<<a<<" "<<b<<" t "<<t.l<<" "<<t.h<<" e "<<e.l<<" "<<e.h<<" mode "<<mode<<" r "<<lowr<<" z "<<zlo<<" target "<<target<<" lb "<<z<<" nodes "<<nodes<<" pass "<<pass<<std::endl;exit(2);
    }
    double dx=t.h-t.l,dy=(e.h-e.l)*min(150.,min(120.,1/max(.0001,1-e.l))+5.+.6/e.h),dv=(double(b)/a-1)*max(2.,t.h*.09);
    if(dv>=max(dx,dy)&&a<b){
        int c=2*a*b/(a+b);
        panel(a,c,t,e,d+1);panel(c+1,b,t,e,d+1);
    }else if(dx>=dy){
        double c=(t.l+t.h)*.5;
        panel(a,b,I(t.l,c),e,d+1);panel(a,b,I(c,t.h),e,d+1);
    }else{
        double c=(e.l+e.h)*.5;
        panel(a,b,t,I(e.l,c),d+1);panel(a,b,t,I(c,e.h),d+1);
    }
}
int main(int argc,char**argv){
   freeVar=true;
   static_assert(std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits==53);
   if(std::fegetround()!=FE_TONEAREST||argc!=6)return 1;
   int a=atoi(argv[1]),b=atoi(argv[2]),l=atoi(argv[3]),h=atoi(argv[4]);
   mode=atoi(argv[5]);
   if(a<3||a>b||b>24||l<6||l>=h||h>49||mode<0||mode>1)return 1;
   for(int i=l;i<h;i++){
       pass=calls=skip=nodes=whole=0;worst=1e6;
       if(i>2*a)return 1;
       I t(i,min(2*a,i+1));
       panel(a,b,t,I(0,.004));
       panel(a,b,t,I(.004,.07999));
       panel(a,b,t,I(.07999,1));
       std::cout<<"PASS "<<a<<" "<<b<<" t "<<i<<" mode "<<mode<<" leaves "<<pass<<" calls "<<calls<<" skip "<<skip<<" nodes "<<nodes<<" margin "<<worst<<std::endl;
   }
}
