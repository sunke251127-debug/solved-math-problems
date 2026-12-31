// Optional search for short decision DAGs over a fixed order of variables.
// The chosen permutations are also stored explicitly. No optimality is required.
#include <algorithm>
#include <array>
#include <bitset>
#include <cmath>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
#include <unordered_set>
using Bits = std::bitset<128>;
using Perm = std::vector<int>;

struct State {
    Bits a, k;
    bool operator==(const State &s) const { return a==s.a && k==s.k; }
};
struct Hash {
    size_t operator()(const State &s) const {
        return std::hash<Bits>{}(s.a) + 173*std::hash<Bits>{}(s.k);
    }
};
struct Search {
    int n;
    Bits full;
    Bits cone[128][2], spread[16][256];
    std::unordered_set<State,Hash> seen;
    Perm rank;
    int limit;
    void init() {
        for (auto &s:spread) for (auto &v:s) v.reset();
        for (int i=0; i<n; ++i) {
            full.set(i);
            for(int side=0;side<2;++side) {
                int d;
                if (!(std::cin>>d) || d<0 || d>n) std::exit(1);
                for(int j=0;j<d;++j) {
                    int v;
                    if (!(std::cin>>v) || v<0 || v>=n) std::exit(1);
                    cone[i][side].set(v);
                }
            }
            Bits mask = cone[i][0] | cone[i][1];mask.set(i);
            for(int b=0;b<256;++b) if((b>>(i%8))&1) spread[i/8][b] |= mask;
        }
        seen.reserve(8192);
    }
    Bits influence(Bits a) const {
        Bits ans;
        for (int i=0;i<(n+7)/8;++i) {
            ans |= spread[i][(a&Bits(255)).to_ulong()];
            a >>= 8;
        }
        return ans;
    }
    void visit(Bits a,Bits k) {
        if(int(seen.size())>=limit || !seen.insert({a,k}).second || a.none()) return;
        int j=0;
        while(!a.test(rank[j])) ++j;
        int x=rank[j];
        a.reset(x);
        for (int s=0;s<2;++s) {
            Bits b=a & ~cone[x][s];
            visit(b, k & ~cone[x][s] & influence(b));
        }
    }
    int cost(const Perm &p,int cap) {
        rank=p;limit=cap;seen.clear();
        visit(full,full);
        return int(seen.size());
    }
    void run(int seed,int trials) {
        Perm best(n),p(n);
        std::iota(best.begin(),best.end(),0);
        int value=100000;
        for(int i=0;i<6;++i) {
            Bits used;
            for(auto &x:p) {
                if (!(std::cin>>x) || x<0 || x>=n || used.test(x)) std::exit(1);
                used.set(x);
            }
            int a=cost(p,value);
            if(a<value) { best=p; value=a; }
        }
        std::mt19937 rng(12341+seed);
        p=best;
        int score=value;
        for(int k=0;k<trials;++k) {
            if(k%(trials/4)==0) { p=best; score=value; }
            double temp=7.*std::pow(.01,(k%(trials/4))*4./trials);
            int i=int(rng()%n),j=int(rng()%n);
            if(i>j) std::swap(i,j);
            if(i==j) continue;
            Perm q=p;
            auto u=q.begin()+i,v=q.begin()+j;
            switch (rng()%5) {
            case 0: std::reverse(u,v+1);break;
            case 1: std::swap(*u,*v);break;
            case 2: std::rotate(u,u+1,v+1);break;
            case 3: std::rotate(u,v,v+1);break;
            default: std::swap(*u,*(u+1));break;
            }
            int allowed=score+int(-std::log((1.+rng())/(1.+rng.max()))*temp);
            int a=cost(q,allowed+1);
            if(a<=allowed) { p=q;score=a; }
            if(score<value) { best=p;value=score; }
        }
        std::cout<<value;
        for(int i:best)std::cout<<" "<<i;
        std::cout<<std::endl;
    }
};
int main(int argc,char**argv) {
    int n,i=0;
    int trials=argc==2?std::min(1000000,std::max(4,std::atoi(argv[1]))):6000;
    while(std::cin>>n) {
        if(n>128||n<1)return 1;
        Search s;s.n=n;s.init();s.run(i++,trials);
    }
    return std::cin.eof()?0:1;
}
