// Independent verification of the local certificate. Requires g++ with
// signed 128-bit integers. No import, data file or output of the Python
// checker is used. We bound probability contributions down, costs up.
// For 6 <= t <= 9 we aggregate every possible row, even the unflagged ones.
// For t >= 10 each edge pays individually.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <tuple>
#include <stdexcept>
#include <vector>

namespace {
using std::min;
using std::max;
using Int=std::int64_t;
using Wide=__int128_t;
constexpr Int unit=1000000000LL;
constexpr Int none=1LL<<55;
Int slices=0, rows=0, direct=0, critical=0;

void check(bool ok) {
    if (!ok) throw std::runtime_error("Unexpected arithmetic or local bound");
}
Int ceil_cost(int mult, int missing, int degree) {
    return (unit*mult*missing+degree-1)/degree;
}

int construction(int t,int s) {
    int result=0;
    for (int m=1;m<=s+1;++m) {
        int core=t+s+2-m;
        int pairs=core*(core-1)/2-(core-t)*(core-t-1)/2;
        result=max(result,core+pairs*m);
    }
    return result;
}

struct Row {
    Int inner=none, leaf=none, other=none;
};
using Key=std::tuple<int,int,int>;  // d,r,L, with L = -1 for an internal incidence
using Ledger=std::map<Key,Row>;

struct Price {
    Int y, h, twiceH;
    int l;
    // Scaled value in 2t units. Use the four disjoint cases directly
    // over one denominator, avoiding cancellation error on zero margins.
    Int primary(bool exterior,int t,int m) const {
        Wide w=twiceH-2;
        Wide denom=Wide(h)*(h-1)*w;
        Wide both_skip=Wide(l)*(l-1)*w;
        Wide one_leader=Wide(l)*(exterior?1:2)*h*w;
        Wide before_switch=exterior?Wide(l)*h*(h-1+l-1):0;
        Wide num=denom+one_leader+both_skip+before_switch;
        Wide paid=Wide(unit)*2*y*num/(twiceH*denom);
        return Int(paid)-2*unit*(t*m+1);
    }
    Int Tfirst(int q) const {
        return unit*y/((twiceH+2*q)*(h+l-2+q));
    }
    Int Ufirst(int top,int bottom=1) const {
        check(top>=0 && bottom>0);
        Wide a=Wide(twiceH)*bottom+2*top;
        return Int(Wide(unit)*2*y*bottom*bottom/(a*(a-2*bottom)));
    }
};

void run_case(int t,int s) {
    const int K=t+s, ans=construction(t,s);
    const int delta=ans-1-construction(t-1,s);
    auto cap=[&](int d){return min(s+1,K-d+1);};
    Ledger ledger;
    const bool combine=t<10;
    for (int m=1;m<=s+1;++m) {
        int h=K+2-m, b=h-t;
        Price price{2*ans-t-1,h,2*h-t-1,0};
        Int prior=price.primary(false,t,m);
        check(prior>=0);
        if (!combine && prior>unit*3*t) continue;
        for (int l=0;l<t;++l,price.twiceH+=2,++price.l) {
            for (int k=0;k<2;++k) {
                int p=t-2+k;
                if (l>p) continue;
                ++slices;
                Int base=price.primary(k,t,m);
                check(base>=prior && (!l || base>prior));
                Int co=price.Tfirst(K), cv=k?price.Ufirst(K):co;
                if (!combine) {
                    // The upper envelope of endpoints uses d >= t-r on
                    // *both* kinds of edge, since every row is nonempty.
                    auto deficit=[&](int x,int mult,Int rate) {
                        return ceil_cost(mult,x,t-x)-(x-l)*rate;
                    };
                    if (!base && !l && co>unit && cv>(1+k)*unit) continue;
                    Int one=max(deficit(l,1,co),deficit(p,1,co));
                    Int two=max(deficit(l,1+k,cv),deficit(p,1+k,cv));
                    if (base>one+two) continue;
                }
                ++direct;
                for (int r=l;r<=p;++r) for (int v=l;v<=p;++v) {
                    if (!combine && !r && !v) continue;  // already checked prior >= 0
                    Int plain=base+(r-l)*co+(v-l)*cv;
                    if (!combine && plain>ceil_cost(1,r,t-r)+ceil_cost(1+k,v,t-v)) continue;
                    int shared=min(r,v)-l;
                    Int start=base+shared*(price.Tfirst(K-1)+(k?price.Ufirst(K-1):price.Tfirst(K-1)));
                    for (int B=1;B<=b+l;++B) {
                        int d=t-1-r+B;
                        if (d>=h) break;
                        Int first=ceil_cost(1,r,d);
                        if (!combine && plain>first+ceil_cost(1+k,v,t-v)) continue;
                        for (int C=1;C<=(k?1:b+l);++C) {
                            int D=t-1-v+C;
                            if (D>=h) break;
                            Int due=first+ceil_cost(1+k,v,D);
                            if (!combine && plain>due) continue;
                            int bill=(d-1)*cap(d)+(D-1)*cap(D)+m;
                            Int left=start-due+(r-l-shared)*price.Tfirst(K-D);
                            int q=v-l-shared;
                            if (!k) {
                                Int slack=left+q*price.Tfirst(K-d);
                                check(slack>0 || (!r && !v && slack==0));
                                if (combine) {
                                    auto& a=ledger[{d,r,-1}].inner;
                                    a=min(a,slack);
                                }
                                continue;
                            }
                            for (int L=0;L<=B;++L) {
                                bool leaf=D==1;
                                if ((leaf && !L) || (!leaf && B==L)) continue;
                                if (L+int(!leaf)>b) continue;
                                if (bill+L+int(!leaf)<delta) continue;
                                if (L && (d-1)*cap(d)+m+L<delta) continue;
                                if (leaf && d*m+L<delta) continue;
                                Int rate=price.Ufirst(K-d);
                                if (leaf && q) {
                                    int top=d*(K+1-d)+L-delta;
                                    rate=max(rate,price.Ufirst(top,q));
                                }
                                Int slack=left+q*rate;
                                if (combine) {
                                    if (!r && v) check(slack!=0);
                                    Row& item=ledger[{d,r,L}];
                                    Int& a=leaf?item.leaf:item.other;
                                    a=min(a,slack);
                                } else check(slack>0 || (!r && !v && slack==0));
                            }
                        }
                    }
                }
            }
        }
    }
    for (const auto& item:ledger) {
        auto [d,r,L]=item.first;
        if (L<0) continue;
        int n=t-1-r, B=d-n;
        auto other=ledger.find({d,r,-1});
        if (n && other==ledger.end()) continue;
        Int inner=n?other->second.inner:0;
        const Row& a=item.second;
        if ((L && a.leaf==none) || (B>L && a.other==none)) continue;
        ++rows;
        Int total=n*inner+2*L*a.leaf+2*(B-L)*a.other;
        if (a.leaf<0 || a.other<0) ++critical;
        if (!r && (a.leaf<0 || a.other<0)) check(total>0);
        // An actual zero row may only occur with no missing incidence.
        check(total>0 || (total==0 && r==0 && L==0 && a.other==0));
    }
}
}

int main() {
    for (int t=6;t<=79;++t) {
        for (int s=(t+1)/2; s*4<9*t+4; ++s) run_case(t,s);
    }
    check(slices==10514610 && direct==16562 && rows==13798 && critical==37);
    std::cout<<"Price slices="<<slices<<", detailed="<<direct
             <<", complete rows="<<rows<<", negative edge rows="<<critical<<" PASS\n";
}
