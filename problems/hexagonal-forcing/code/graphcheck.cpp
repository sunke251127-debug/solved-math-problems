// C++17. Check a stream of whitespace-separated q:r cells, one system per line.
// This code uses two independent triangular sublattices as vertex coordinates.
// No information about the intended pieces or terminals is supplied.
// Outputs h, |V|, |E|, strong components, sources, sinks, f, #MIS, histogram.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <stdexcept>
#include <vector>

namespace {
using XY=std::pair<int,int>;
// Optional 128-bit masks for the larger offset examples. Counts stay 64-bit.
// The verifier checks the count range and accepts at most 256 pairs.
#ifdef WIDE_MASK
using Mask=__uint128_t;
#else
using Mask=std::uint64_t;
#endif
constexpr int width=8*sizeof(Mask);
constexpr int limit=256;
Mask bit(int x){return Mask(1)<<x;}
int first(Mask x){
#if defined(WIDE_MASK)
    const auto lo=std::uint64_t(x);
    return lo?__builtin_ctzll(lo):64+__builtin_ctzll(std::uint64_t(x>>64));
#elif defined(__GNUC__) || defined(__clang__)
    return __builtin_ctzll(x);
#else
    int d=0;while(!(x&1)){d++;x>>=1;}return d;
#endif
}
int weight(Mask x){
#if defined(WIDE_MASK)
    return __builtin_popcountll(std::uint64_t(x))+__builtin_popcountll(std::uint64_t(x>>64));
#elif defined(__GNUC__) || defined(__clang__)
    return __builtin_popcountll(x);
#else
    int r=0;while(x){r++;x&=x-1;}return r;
#endif
}

struct Verify{
    int n=0;
    Mask dn[width]={},up[width]={};
    std::uint64_t hist[width+1]={};
    std::array<std::vector<int>,limit> adj;
    std::array<int,limit> mate;
    std::bitset<limit> reach[limit];
    std::map<XY,int> black,white;
    static int number(std::map<XY,int>&tab,int q,int r){
        auto a=tab.emplace(XY{q,r},int(tab.size()));return a.first->second;
    }
    void edge(int x,int y){
        assert(x<limit&&y<limit);
        if(std::find(adj[x].begin(),adj[x].end(),y)==adj[x].end())adj[x].push_back(y);
    }
    void place(int q,int r){
        // Top white W(q,r). Upper-right black B(q,r).
        int v=number(black,q,r), w=number(black,q,r-1), z=number(black,q-1,r);
        int a=number(white,q,r), b=number(white,q+1,r-1), c=number(white,q,r-1);
        edge(v,a);edge(v,b);edge(w,b);edge(w,c);edge(z,c);edge(z,a);
    }
    bool augment(int x,std::bitset<limit>& visited){
        for(int w:adj[x])if(!visited[w]){
            visited.set(w);
            if(mate[w]<0||augment(mate[w],visited)){
                mate[w]=x;return true;
            }
        }
        return false;
    }
    // A confirmed 1 freezes all its strict successors. A confirmed 0 freezes
    // all its strict predecessors. At a leaf precisely the other variables
    // can be flipped individually. Every completion has a unique branch.
    void generate(Mask undecided,Mask frozen){
        if(!undecided){
            auto& entry=hist[n-weight(frozen)];
            if(++entry==0)throw std::overflow_error("histogram overflow");
            return;
        }
        int x=first(undecided);
        undecided^=bit(x);
        generate(undecided&~up[x],frozen|up[x]);
        generate(undecided&~dn[x],frozen|dn[x]);
    }
    void solve(const std::set<XY>& S){
        const int h=int(S.size());
        const XY D[6]={{1,0},{0,1},{-1,1},{-1,0},{0,-1},{1,-1}};
        std::set<XY> seen={*S.begin()};
        std::vector<XY> queue={*S.begin()};
        for(size_t j=0;j<queue.size();j++){
            auto [q,r]=queue[j];
            place(q,r);
            for(auto [a,b]:D){
                if(XY p(q+a,r+b);S.count(p)&&seen.insert(p).second)queue.push_back(p);
            }
        }
        assert(seen==S&&black.size()==white.size());
        int N=int(black.size()),e=0;
        mate.fill(-1);
        for(int x=0;x<N;x++){
            e+=int(adj[x].size());
            std::bitset<limit> used;
            if(!augment(x,used))throw std::logic_error("missing perfect matching");
        }
        assert(2*N-e+h==1);
        for(int x=0;x<N;x++)for(int w:adj[x])reach[x].set(mate[w]);
        for(int z=0;z<N;z++)for(int x=0;x<N;x++)if(reach[x][z])reach[x]|=reach[z];
        std::vector<int> roots;
        for(int x=0;x<N;x++){
            bool fresh=true;
            for(int y:roots)if(reach[x][y]&&reach[y][x]){fresh=false;break;}
            if(fresh)roots.push_back(x);
        }
        n=int(roots.size());
        assert(n>0&&n<=width);
        std::sort(roots.begin(),roots.end(),[&](int a,int b){return reach[a].count()>reach[b].count();});
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)
            if(i!=j&&reach[roots[i]][roots[j]]){up[i]|=bit(j);dn[j]|=bit(i);}
        generate(n==width?~Mask(0):bit(n)-1,0);
        int s=0,t=0,f=0;
        for(int i=0;i<n;i++){s+=!dn[i];t+=!up[i];}
        std::uint64_t count=0;
        while(f<=n&&hist[f]==0)f++;
        assert(f<=n);
        for(int i=f;i<=n;i++){
            if(~std::uint64_t(0)-count<hist[i])throw std::overflow_error("total overflow");
            count+=hist[i];
        }
        std::cout<<h<<','<<2*N<<','<<e<<','<<n<<','<<s<<','<<t<<','<<f<<','<<count<<',';
        for(int i=f;i<=n;i++)if(hist[i])std::cout<<(i==f?"":" ")<<i<<'='<<hist[i];
        std::cout<<'\n';
    }
};
}
int main(){
    std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
    std::string line;
    while(std::getline(std::cin,line)){
        std::istringstream row(line);std::set<XY> S;
        int q,r;char sep;
        while(row>>q>>sep>>r){
            if(sep!=':'||!S.emplace(q,r).second)throw std::runtime_error("bad cell");
        }
        if(!S.empty())Verify().solve(S);
    }
}
