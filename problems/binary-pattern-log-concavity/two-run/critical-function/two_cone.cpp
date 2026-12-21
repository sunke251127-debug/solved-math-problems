#include "two_cone.hpp"
namespace cone{
static int deepest=0;
bool cover(int p,bool rot,I a,I w,I h,int dep=0){
   double score0=-1e5;
   double da=0,dw=0,dh=0;
   ++calls;
   try{
     Param y(p,rot,a,w,h);
     if(!y.need){++skip0;return true;}
     a=y.A;w=y.w;h=y.h;
     double yh=max(.000001,y.x.h);
     da=(a.h-a.l)*max(2.,max(2*(1-w.l),w.h/(.035+yh)));
     dw=(w.h-w.l)*max(2.5,max(a.h/(.035+yh),1.5/(1.-w.l+1./(p*p*.22))));
     dh=(h.h-h.l)*max(2.*p,min(1./max(.0000000001,h.h),10.*p));
     if(dep>25||max({da,dw,dh})<=.7){
         double width=max({da,dw,dh});
         nlevel=width>.25?3:width>.13?4:width>.07?5:width>.03?6:7;
         double cost=p==4 ? .48 : (p==3 && y.e.l<=.1 ? .27 : 0.);
         score0=score(y)-cost;
         if(score0<.012 && mainlow<.4 && (score0>-.4||max({da,dw,dh})<.1))score0=score(y,.0625)-cost;
         if(score0<.012 && mainlow<.4 && (score0>-.2||max({da,dw,dh})<.04))score0=score(y,.03125)-cost;
         if(score0<.012 && max({da,dw,dh})<.01)score0=score(y,.015625)-cost;
         if(p>=5&&score0<=.01&&mainlow>.12){
             double f=h.l/h.h;
             if(f<.4)dh=max(dh,.8);
             else dh=max(dh,(1-f)*.57);
             dw=max(dw,.48*(w.h-w.l)/max(.00001,w.h));
         }
         if(score0>.01&&isfinite(score0)){best=min(best,score0);++pass;deepest=max(dep,deepest);return true;}
     }
     if(dep>=62||calls>500000){
         cerr<<setprecision(12)<<"FAIL p "<<p<<" rot "<<rot<<" A "<<a<<" w "<<w<<" h "<<h<<" score "<<score0<<" dep "<<dep<<" pass "<<pass<<" calls "<<calls<<" nodes "<<nodes1<<endl;
         cerr<<"x "<<y.x<<" e "<<y.e<<" V "<<y.V<<" W "<<y.W<<" mu "<<y.mu<<" d "<<y.dd<<" I "<<y.Inv<<" cap "<<y.cap<<endl;
         return false;
     }
   }catch(Split&){
     if(dep>=62){cerr<<"split "<<p<<" "<<rot<<" "<<a<<w<<h<<endl;return false;}
     if(!dw){dw=w.h-w.l;da=a.h-a.l;dh=h.h-h.l;}
   }
   I* s=dh>=max(da,dw)?&h:(dw>=da?&w:&a);
   double m=(s->h+s->l)/2,t=s->h;
   s->h=m;
   if(!cover(p,rot,a,w,h,dep+1))return false;
   s->l=m;s->h=t;
   return cover(p,rot,a,w,h,dep+1);
}
int run(int argc,char**argv){
   static_assert(numeric_limits<double>::is_iec559 && numeric_limits<double>::digits==53);
   if(argc!=3||fegetround()!=FE_TONEAREST)return 1;
   int p=atoi(argv[1]),rot=atoi(argv[2]);
   if(p<3||p>24||rot<0||rot>1)return 1;
   I a(0,rot?.84:.66),w(0,1),h(0,p==3?.72:(p==4?.30:.41));
   if(!cover(p,rot,a,w,h))return 2;
   cout<<"PASS "<<p<<" rot "<<rot<<" pass "<<pass<<" calls "<<calls<<" depth "<<deepest<<" nodes "<<nodes0<<" direct "<<nodes1<<" margin "<<best<<endl;
   return 0;
}
}
int main(int argc,char**argv){return cone::run(argc,argv);}
