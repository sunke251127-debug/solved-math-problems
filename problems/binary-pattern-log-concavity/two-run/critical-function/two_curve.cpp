// Four-direction comparison and envelope Hessian on the middle slope band.
// Proof and coordinate conventions in 16-curve.md.
#include "two_curve_series.hpp"
namespace box {
struct Base{
    I t,v,e,q,H,g0,g,j,j1,g1,al,om,eta,W,b,f,V,c,x,et,l1;
    Base(I t,I v,I e,I q):t(t),v(v),e(e),q(q){
        H=t*v;
        I y=sq(H);
        I r=I(1)/12+y*(-I(1)/720+y*(I(1)/30240+y*(-I(1)/1209600+y*(I(1)/47900160+sym(1e-10)))));
        I rp=I(1)/12+y*(-I(3)/720+y*(I(5)/30240+y*(-I(7)/1209600+y*(I(9)/47900160+sym(1e-9)))));
        j=I(.5)+H*r;j1=rp;
        g0=1+H*j;g=g0-H;
        g1=I(.5)+H*(r+rp);
        I dw=eminus(t);al=t*dw/(1-dw);
        om=1-y*(I(1)/12+y*(-I(1)/240+y*(I(1)/6048+y*(-I(1)/172800+y*(I(1)/5322240+sym(1e-9))))));
        eta=al*(t+al);
        W=om-eta;
        b=t/2-g0+al;f=e*(1-sq(e));
        c=om+e*W;
        V=c+sq(b)*f;
        x=(1-sq(e))*sq(g)/(4*sq(e)*eta);
        et=b*f/t;l1=2*b/t;
    }
    bool valid()const{
        return x.l<=810&&x.h>=70&&(sq(q)*x).l<=(I(1)/70).h;
    }
};
struct Grid{
    int cells=0,skip=0;
    const Data& d;
    Grid(const Data& d):d(d){}
    virtual bool ok(Base& a,bool show)=0;
    void cover(I t,I v,I e,I q,int depth=0){
        Base a(t,v,e,q);
        if(!a.valid()){skip++;return;}
        if(ok(a,depth>=65)){cells++;return;}
        if(depth>=65){
          std::cerr<<std::setprecision(12)<<"fail "<<t<<v<<e<<q<<" stats "<<cells<<" "<<skip<<std::endl;std::exit(3);
        }
        double mx=0;
        I* choice=nullptr;
        auto split=[&](I& x,double s){
            double d=(x.h-x.l)*s;
            if(d>mx)mx=d,choice=&x;
        };
        split(t,1);split(e,120);split(v,100);split(q,45);
        I& z=*choice;
        double m=(z.l+z.h)*.5,r=z.h;
        z.h=m;cover(t,v,e,q,depth+1);
        z.l=m;z.h=r;cover(t,v,e,q,depth+1);
    }
    void run(int a,int b){
        Rng p=d.panel;
        cover(I(p.l,p.u)/100,I(0,1)/55,I(a,b)/1000,I(0,1)/p.r);
    }
};
struct Slope:Grid{
   int dir;
   Series h,t,e;
   double worst=10;
   Slope(const Data& d,int a):Grid(d),dir(a),h(d,a,0,-1,.0006),t(d,a,1,-1,.0001),e(d,a,3,-1,.0006){}
   bool ok(Base& a,bool show){
       Tval z(d,a.H,a.t,a.q,a.e);
       I u=t(z)+a.v*h(z)+a.et*e(z);
       double score=a.e.l>.88?u.l:-u.h;
       if(show)std::cerr<<"B "<<u<<" x "<<a.x<<std::endl;
       if(score>.005){worst=min(score,worst);return true;}
       return false;
   }
   void run(){
       Grid::run(800,865);Grid::run(905,950);
       std::cout<<"slope "<<d.panel.l<<" "<<dir<<" "<<cells<<" "<<skip<<" "<<worst
           <<" size "<<h.data.size()<<" "<<t.data.size()<<" "<<e.data.size()<<std::endl;
   }
};
struct Rank:Grid{
   int dir;
   Series s;
   double worst=10,high=0;
   Rank(const Data& d,int a):Grid(d),dir(a),s(d,a,2,-1,.025,a?0:-1){}
   bool ok(Base& a,bool show){
       Tval z(d,a.H,a.t,a.q,a.e);
       I u=s(z);
       double score=dir?u.l:-u.h;
       if(show)std::cerr<<"Q "<<u<<" x "<<a.x<<std::endl;
       if(dir?(score>.2):(score>.6&&u.l>-5)){
           worst=min(worst,score);high=max(high,mag(u));return true;
       }
       return false;
   }
   void run(){
       Grid::run(860,910);
       std::cout<<"rank "<<d.panel.l<<" "<<dir<<" "<<cells<<" "<<skip<<" "<<worst<<" "<<high
           <<" size "<<s.data.size()<<" "<<s.rad<<std::endl;
   }
};
}
namespace box {
struct Hesse:Grid{
    Series ph,pt,pe,phh,pht,phe,ptt,pte,pee;
    int eval0=0,eval1=0;
    Hesse(const Data& d):Grid(d),ph(d,0,0,-1,.0005),pt(d,0,1,-1,.00006),pe(d,0,3,-1,.0015),
      phh(d,0,0,0,.01),pht(d,0,0,1,.0004),phe(d,0,0,3,.005),ptt(d,0,1,1,.00012),
      pte(d,0,1,3,.0005),pee(d,0,3,3,.04) {}
    bool ok(Base& a,bool show){
        eval0++;
        I t=a.t,v=a.v,q=a.q,e=a.e,b=a.b,f=a.f,et=a.et,y=sq(t),V=a.V,c=a.c;
        Tval z(d,a.H,t,q,e);
        I h=ph(z),u=pt(z)+v*h,g=pe(z);
        I w=-(y/V)*(u+et*g);
        if(w.l>.03||w.h<-.03)return true;
        w=meet(w,I(-.03,.03));
        I l0=-f*(g+b*w/t)/2,l1=(u+c*w/y)/a.l1;
        if(l0.l>l1.h||l1.l>l0.h)return true;
        I l=meet(l0,l1);
        // P_t=A_l l_t + P_w w_t, P_e=A_l l_e + P_w w_e.
        I vv=t*h+l*(2*t*a.j);
        bool stat=w.l<=0&&w.h>=0;
        if(!show&&stat&&(!(l.l>-.15&&l.h<-.066&&vv.l>7&&vv.h<12)))return false;
        eval1++;
        I hh=phh(z),ht=pht(z),he=phe(z);
        I tt=ptt(z)+v*(2*ht+v*hh),te=pte(z)+v*he,ee=pee(z);
        I dcom=(1+e)*a.om*(2+a.H-2*a.g0)-e*a.eta*(2-t-2*a.al);
        I ltt=2*a.W/y,lee=2*(1-3*sq(e))/sq(f);
        I T=tt-l*ltt-w*(2*c-dcom)/(t*y),E=ee-l*lee,B=te+w*a.W/y;
        I hess=T+et*(2*B+et*E),L=B+et*E;
        I ww=sq(y/V)*hess;
        I wl=(y/V)*(f/2)*(L-(t*b/V)*hess);
        if(show)std::cerr<<"ww "<<ww<<" wl "<<wl<<" W "<<w<<" l "<<l<<" v "<<vv<<std::endl;
        if(!(ww.l>45&&ww.h<190&&mag(wl)<2.0))return false;
        if(!stat)return true;
        l0=-f*g/2;l1=u/a.l1;
        if(l0.l>l1.h||l1.l>l0.h)return true;
        l=meet(l0,l1);
        vv=t*h+l*(2*t*a.j);
        T=tt-l*ltt;E=ee-l*lee;B=te;
        hess=T+et*(2*B+et*E);L=B+et*E;
        if(hess.l<=0)return false;
        I R=h+t*(ht+v*hh)+2*l*a.g1;
        I S=t*he;
        I U=y*(hh+2*l*a.j1);
        I el=-f/2,ev=-f*t*a.j;
        I rl=R+et*S;
        // projection on t at fixed l, v
        I A=(T*E-sq(B))/hess;
        I D=(S*(T+et*B)-R*L)/hess;
        I ll=sq(el)*A,lv=el*(D+ev*A),v2=U-sq(rl)/hess+ev*(2*D+ev*A);
        if(show)std::cerr<<"ll "<<ll<<" lv "<<lv<<" vv "<<v2<<" x "<<a.x<<" tt "<<tt<<" B "<<B<<" E "<<E<<std::endl;
        I m=4*ll-2*l+4*v*lv+sq(v)*v2,n=2*ll+v*lv;
        if(show)std::cerr<<"M "<<m<<" N "<<n<<std::endl;
        return l.l>-.15&&l.h<-.066&&vv.l>7&&vv.h<12&&ll.l>.003&&ll.h<.04&&
               lv.l>-.9&&lv.h<.1&&v2.l>20&&v2.h<170&&m.l>.145&&m.h<.39&&mag(n)<.06;
    }
    void run(){
        Grid::run(865,905);
        std::cout<<"hess "<<d.panel.l<<" "<<cells<<" "<<skip<<" "<<eval0<<" "<<eval1<<std::endl;
    }
};
}
namespace box {
struct Centers{
    const Data&d;
    Series z,h,t,e;
    Centers(const Data& a):d(a),z(d,0,-1,-1,1e-11),h(d,0,0,-1,1e-6),t(d,0,1,-1,1e-7),e(d,0,3,-1,1e-6){}
    void one(int K,int p,int x0,int center,int den=1000000){
        I v=I(1)/p,q=I(1)/(K+1),x=I(x0)/den;
        auto val=[&](I u,int mode){
            Base b(u,v,I(.88),q);
            // positive g on this domain
            I a=1/rt(1+4*x*b.eta/sq(b.g));
            require(a.l>.865&&a.h<.905&&u.l>d.panel.l*.01&&u.h<d.panel.u*.01);
            require(q.h<1./d.panel.r);
            Base c(u,v,a,q);
            Tval s(d,c.H,u,q,a);
            I fh=h(s),ft=t(s)+v*fh,fe=e(s);
            I fw=-(sq(u)/c.V)*(ft+c.et*fe);
            if(mode==-1)require(fw.l>0);
            if(mode==1)require(fw.h<0);
            if(mode==0){
                require(mag(fw)<.0001);
                I f=z(s);
                std::cout<<"center "<<K<<" "<<p<<" "<<x0<<" "<<std::setprecision(17)<<lo(f.l-2e-10)<<" "<<hi(f.h);
            }
            if(mode==2){
                I l=meet(-c.f*fe/2,ft/c.l1);
                I u0=u*(fh+2*l*c.j);
                I r=-2*l-v*u0;
                std::cout<<" "<<lo(l.l)<<" "<<hi(l.h)<<" "<<lo(r.l)<<" "<<hi(r.h)<<std::endl;
            }
        };
        val(I(center-500)/10000000,-1);
        val(I(center+500)/10000000,1);
        val(I(center)/10000000,0);
        val(I(center-500,center+500)/10000000,2);
    }
};
}

int main(int argc,char**argv){
    using namespace box;
    if(argc!=4||std::fegetround()!=FE_TONEAREST)return 2;
    static_assert(std::numeric_limits<double>::is_iec559&&std::numeric_limits<double>::digits==53);
    static_assert(std::numeric_limits<F>::is_iec559&&std::numeric_limits<F>::digits==64);
    auto x=original(argv[1]);
    std::ifstream in(argv[2]);
    int K,p,z,l,h,now=88;
    bool more=bool(in>>K>>p>>z>>l>>h);
    for(auto panel:panels){
        {
            box::Data d(x,panel,false);
            for(int a=0;a<4;a++)Slope(d,a).run();
        }
        box::Data d(x,panel,true);
        for(int a=0;a<4;a++)Rank(d,a).run();
        Hesse(d).run();
        if(more&&l<panel.u*100000){
            Centers c(d);
            while(more&&l<panel.u*100000){
                require(K==now&&K<=277&&55<=p&&p<=3000&&z>70000000&&z<810000000);
                require(l>110000000&&l<162500000&&h>110000000&&h<162500000);
                if(p>55)c.one(K,p-1,z,l);
                c.one(K,p,z,h);
                ++now;
                more=bool(in>>K>>p>>z>>l>>h);
            }
        }
    }
    require(now==278&&!more&&in.eof());
    for(int ix:{2,3}){
        Rng panel=panels[ix];
        box::Data d(x,panel,true);
        Centers trial(d);
        std::ifstream src(argv[3]);int offset,k,weight,r[4];
        while(src>>offset>>k>>weight>>r[0]>>r[1]>>r[2]>>r[3]){
            require(offset>=2&&offset<55&&k>=232&&k<10000&&weight>=1200000&&weight<=1600000);
            for(int a=0;a<4;a++)if(panel.l*100000<=r[a]&&r[a]<panel.u*100000){
                int p0=55+a;
                std::cout<<"offset "<<offset<<" ";
                trial.one(k,p0,weight,r[a],p0*p0);
            }
        }
        require(src.eof());
    }
}
