// Finite lattice over 3.5<=t<=64, p>=55, be>=1 and 0<lambda<=100*k^2.
// Extends two_structure_09.cpp with centered remainder estimates and a variable 55/p.
// See 10-integral.md for the new bounds.
namespace lattice_test {
constexpr int pmin=55, earlyT=20;
}
#include "two_structure_lattice.hpp"

using continuous_test::operator<<;
long long attempts=0,leaves=0,discard=0;
double minscore=1;
void cover(I t,I e,I q,I v=I(0,1),int depth=0){
    // For q bounded away from zero retain only integral row indices.
    if(q.l>=.02){
        I range=1/sq(q); double r0=max(124.,ceil(range.l)),r1=floor(range.h);
        if(r0>r1){ ++discard; return; }
        q=meet(q,1/rt(I(r0,r1)));
    }
    // Retain only integral p when 55/p is sufficiently far from zero.
    if(v.l>.1){
        I range=I(lattice_test::pmin)/v;
        double p0=max(double(lattice_test::pmin),ceil(range.l)),p1=floor(range.h);
        if(p0>p1){++discard;return;}
        v=meet(v,I(lattice_test::pmin)/I(p0,p1));
    }
    lattice_test::Param p(t,e,q,v);
    if((e*p.b).h<1||
       (sq(p.x)*p.mu).l>p.lim.h||p.x.l>(I(1)/124).h){++discard;return;}
    double dt=(t.h-t.l)/(.04*t.h);
    double de=(e.h-e.l)/min(.045,(1.04-e.h)*.23);
    double dq=(q.h-q.l)/max(.006,.09*q.l);
    if(t.h<=9) {dt*=.65;de*=.7;dq*=.7;}
    if(e.h>.92 && e.l<.999 && q.h>.05){dq*=1.2;de*=3.5;dt*=.65;}
    if(e.l>.999) {dt*=.3;dq*=.55;}
    double dv=.05*t.h*(v.h-v.l);
    double score=-1;double scale=max(max(dt,de),dq);
    if(scale<=1.5 || (t.l>=30&&scale<=2.5)){
        ++attempts;
        try{score=lattice_test::evaluate(p);}catch(Split&){}
        if(score>0){minscore=min(minscore,score); ++leaves; return;}
    }
    if(depth>=65){
        std::cerr<<std::setprecision(15)<<"failed "<<t<<e<<q<<v<<" score "<<score<<" leaves "<<leaves<<" attempts "<<attempts<<"\n";
        exit(2);
    }
    I *a=&t;
    if(dv>=scale)a=&v;
    else if(de>=max(dt,dq))a=&e;
    else if(dq>dt)a=&q;
    double m=(a->l+a->h)*.5,z=a->h;
    a->h=m;cover(t,e,q,v,depth+1);
    a->l=m;a->h=z;cover(t,e,q,v,depth+1);
}
int main(int argc,char**argv){
    static_assert(std::numeric_limits<double>::is_iec559 &&
                  std::numeric_limits<double>::digits==53);
    if(std::fegetround()!=FE_TONEAREST || argc!=3) return 2;
    int l=std::atoi(argv[1]),u=std::atoi(argv[2]);
    if(l<3 || u>64 || u<=l || (l<8 && u>8) || (l<lattice_test::earlyT && u>lattice_test::earlyT))return 3;
    if(sq(I(.09)).l<=(I(1)/124).h)return 4;
    cover(I(l==3?3.5:l,u),I(0,1),I(0,.09));
    std::cout<<std::setprecision(9)<<"PASS "<<(l==3?3.5:l)<<" "<<u<<" leaves "<<leaves
             <<" attempts "<<attempts<<" skip "<<discard<<" margin "<<minscore<<"\n";
}
