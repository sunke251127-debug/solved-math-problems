// Fixed-cover verification for t=4,5. C++17. The integer upper bound
// at a node is also valid if the partial counts cannot be completed.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using std::min;
using std::max;
constexpr int N = 5, masks = 1 << N;
using Counts = std::array<int, N>;
using Table = std::array<int, masks>;

struct Check {
    int t, full, low, high, inner = 0, edge_count = 0;
    std::uint64_t roots = 0, nodes = 0, survivors = 0;
    Counts deg{}, size{}, rest{};
    Table pop{}, count{}, used{}, optimum{};
    std::vector<int> pairs, columns, inside;
    std::array<std::vector<int>, masks> bits{}, choices{};
    std::array<std::vector<int>, N> independent{};

    explicit Check(int t_) : t(t_), full((1<<t)-1),
        low(t+(t+1)/2), high(t+(9*t+3)/4) {
        for (int j=1; j<=full; ++j) {
            for (int i=0; i<t; ++i)
                if (j&(1<<i)) bits[j].push_back(i);
            pop[j] = static_cast<int>(bits[j].size());
            if (pop[j]==2) pairs.push_back(j);
            columns.push_back(j);
        }
        std::stable_sort(columns.begin(), columns.end(),
            [this](int x,int y){ return pop[x] < pop[y]; });
        for (int k=low; k<=high; ++k)
            for (int b=1; b<=k-t+1; ++b)
                optimum[k]=max(optimum[k], t+b+(k-t+2-b)*(t*b+t*(t-1)/2));
    }

    // For a fixed integer choice of row sizes and an initial segment of
    // column multiplicities, compute the best possible remaining score.
    bool can_reach(int free_rows, int assigned, int next) const {
        Table price{};
        for (int j=1; j<=full; ++j) {
            int l=j&-j;
            price[j]=max(price[j-l], rest[bits[l][0]]);
        }
        for (int j=1; j<=full; ++j)
            price[j]+=used[j]+t-pop[j];
        int need=low, bill=0;
        for (int e:inside) {
            int p=1000;
            for (int j:choices[e]) p=min(p,price[j]);
            p=max(t-1,p);
            need=max(need,p+1);
            bill+=p;
        }
        if (need>high) return false;
        for (int i=0; i<t; ++i) if (rest[i]) {
            int p=1000;
            for (int j:independent[i]) p=min(p,price[j]-1);
            p=max(t-1,p);
            need=max(need,p+1);
            bill+=rest[i]*p;
        }
        if (need>high) return false;
        for (int a=0; a<next; ++a) {
            int x=columns[a];
            if (!count[x]) continue;
            for (int i:bits[x]) {
                int p=1000;
                for (int j:independent[i])
                    if ((x&j)==(1<<i)) p=min(p,price[j]-1);
                p=max(t-1,p);
                need=max(need,p+1);
                bill+=count[x]*p;
            }
        }
        int points=assigned;
        if (free_rows) points+=free_rows/pop[columns[next]];
        for (int k=need; k<=high; ++k)
            if (t+points+k*edge_count-bill >= optimum[k]) return true;
        return false;
    }

    void visit(int pos,int free_rows,int assigned) {
        ++nodes;
        while (free_rows && pos<full) {
            bool available=true;
            for (int i:bits[columns[pos]])
                if (!rest[i]) { available=false; break; }
            if (available) break;
            ++pos;
        }
        if (free_rows && pos==full) return;
        if (!can_reach(free_rows,assigned,pos)) return;
        if (!free_rows) {
            std::cerr<<"Unexcluded configuration t="<<t<<" inner="<<inner<<" counts";
            for (int x=1;x<=full;++x) std::cerr<<" "<<count[x];
            std::cerr<<"\n";
            throw std::runtime_error("strict bound failed");
        }
        ++survivors;
        int x=columns[pos], limit=high;
        for (int i:bits[x]) limit=min(limit,rest[i]);
        for (int n=0;n<=limit;++n) {
            count[x]=n;
            visit(pos+1,free_rows-n*pop[x],assigned+n);
            if (n<limit) {
                for (int i:bits[x]) --rest[i];
                for (int j=1; j<=full; ++j) if (j&x) ++used[j];
            }
        }
        for (int i:bits[x]) rest[i]+=limit;
        for (int j=1; j<=full; ++j) if (j&x) used[j]-=limit;
        count[x]=0;
    }

    void rows(int i, int total) {
        if (i==t) {
            ++roots;
            edge_count=total+static_cast<int>(inside.size());
            rest=size;
            visit(0,total,0);
            return;
        }
        int limit=high-deg[i];
        if (i && deg[i]==deg[i-1]) limit=min(limit,size[i-1]);
        for (int b=1; b<=limit; ++b) {
            size[i]=b;
            rows(i+1,total+b);
        }
    }

    void run() {
        // The complete internal graph was proved analytically.
        for (inner=0;inner<(1<<pairs.size())-1;++inner) {
            deg.fill(0);
            inside.clear();
            for (int a=0;a<static_cast<int>(pairs.size());++a) if (inner&(1<<a)) {
                int e=pairs[a];
                inside.push_back(e);
                for (int i:bits[e]) ++deg[i];
            }
            if (!std::is_sorted(deg.begin(),deg.begin()+t,std::greater<int>())) continue;
            for (auto& s:independent) s.clear();
            for (auto& s:choices) s.clear();
            for (int j=1;j<=full;++j) {
                int chosen=0, num=0;
                for (int e:inside) if ((e&j)==e) {chosen=e; ++num;}
                if (!num) for (int i:bits[j]) independent[i].push_back(j);
                if (num==1) choices[chosen].push_back(j);
            }
            rows(0,0);
        }
        std::cout<<"t="<<t<<" s="<<low-t<<".."<<high-t
                 <<" rows="<<roots<<" nodes="<<nodes<<" branched="<<survivors<<" PASS\n";
    }
};
}
int main() {
    Check(4).run();
    Check(5).run();
}
