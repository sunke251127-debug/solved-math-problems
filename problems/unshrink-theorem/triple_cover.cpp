// Compile with g++ -O3 -std=c++17 triple_cover.cpp -o triple_cover
// triple_cover m [smallest-triple-sum-low smallest-triple-sum-high] [certificate-file]
#define BASE_LAYERS_NO_MAIN
#include "base_layers.cpp"
#include <fstream>
#include <limits>
#include <string>

using Mask = std::uint64_t;
using Triple = std::array<int,3>;
struct Totals {
    Mask profiles = 0, templates = 0, blocks = 0;
};

std::vector<Triple> triples(int sum, int cap) {
    std::vector<Triple> result;
    for (int a=78; 3*a<=sum && a<=cap; ++a)
        for (int b=std::max(a,sum-a-cap); 2*b<=sum-a; ++b)
            result.push_back({a,b,sum-a-b});
    return result;
}

// Keep exactly the subsets whose weight is at most cap. An item of index i weighs 2i+1.
std::vector<int> supported(Mask bag, const std::vector<Triple>& candidates, int cap) {
    std::vector<std::vector<Mask>> by_sum(cap+1);
    by_sum[0].push_back(0);
    int total=0;
    for(int i=0; i<m; ++i) {
        Mask bit=Mask(1)<<i;
        if (!(bag&bit)) continue;
        int weight=2*i+1;
        total+=weight;
        for(int s=cap-weight; s>=0; --s)
            for(Mask u:by_sum[s]) by_sum[s+weight].push_back(u|bit);
    }
    std::vector<int> hits;
    for(size_t i=0; i<candidates.size(); ++i) {
        Triple t=candidates[i];
        if(t[0]+t[1]+t[2]!=total) throw std::logic_error("wrong bag sum");
        // Test the two sums with the shortest lists. The complement has the third sum.
        std::sort(t.begin(),t.end(),[&](int x,int y){return by_sum[x].size()<by_sum[y].size();});
        bool found=false;
        for(Mask u:by_sum[t[0]]) {
            for(Mask v:by_sum[t[1]]) if(!(u&v)) { found=true; break; }
            if(found) break;
        }
        if(found) hits.push_back(static_cast<int>(i));
    }
    return hits;
}

std::array<Mask,3> witness(const Triple& a,const Triple& b,const Triple& c) {
    Profile residual{};
    for(int i=0;i<3;++i) {
        residual[i]=a[i]; residual[3+i]=b[i]; residual[6+i]=c[i];
    }
    std::array<Mask,3> bags{};
    for(int k=m;k>0;--k) {
        Profile key=residual;
        std::sort(key.begin(),key.end());
        int v=choose(k,key);
        auto p=std::find(residual.begin(),residual.end(),v);
        if(p==residual.end() || v<2*k-1) throw std::runtime_error("missing partition");
        bags[(p-residual.begin())/3] |= Mask(1)<<(k-1);
        *p-=2*k-1;
    }
    if(residual!=Profile{}) throw std::logic_error("nonzero residual");
    return bags;
}

// Each row (i,j) contains the indices of third triples still requiring a proof.
void cover_block(const std::vector<Triple>& a,const std::vector<Triple>& b,
                 const std::vector<Triple>& c,int cap,Totals& stats,std::ofstream& certificate) {
    if(a.empty()||b.empty()||c.empty()) return;
    size_t width=(c.size()+63)/64, rows=a.size()*b.size();
    std::vector<Mask> missing(rows*width), allowed(b.size()*width);
    std::vector<int> counts(b.size());
    for(size_t j=0;j<b.size();++j)
        for(size_t k=0;k<c.size();++k) if(b[j][2]<=c[k][0]) {
            allowed[j*width+k/64]|=Mask(1)<<(k%64); ++counts[j];
        }
    for(size_t i=0;i<a.size();++i)
        for(size_t j=0;j<b.size();++j) if(a[i][2]<=b[j][0]) {
            std::copy_n(&allowed[j*width],width,&missing[(i*b.size()+j)*width]);
            stats.profiles+=counts[j];
        }
    ++stats.blocks;
    for(size_t row=0;row<rows;++row) for(size_t word=0;word<width;++word) {
        while(Mask left=missing[row*width+word]) {
            int k=static_cast<int>(64*word+__builtin_ctzll(left));
            auto bags=witness(a[row/b.size()],b[row%b.size()],c[k]);
            if((bags[0]&bags[1]) || (bags[1]&bags[2]) || (bags[2]&bags[0]) ||
               (bags[0]|bags[1]|bags[2])!=((Mask(1)<<m)-1)) throw std::logic_error("invalid bags");
            auto ia=supported(bags[0],a,cap), ib=supported(bags[1],b,cap), ic=supported(bags[2],c,cap);
            std::vector<Mask> hits(width);
            for(int z:ic) hits[z/64]|=Mask(1)<<(z%64);
            for(int x:ia) for(int y:ib) {
                size_t pos=(x*b.size()+y)*width;
                for(size_t w=0;w<width;++w) missing[pos+w]&=~hits[w];
            }
            if(missing[row*width+word]==left) throw std::logic_error("template missed seed");
            if(certificate.is_open()) {
                certificate<<std::hex<<bags[0]<<' '<<bags[1]<<"\r\n";
                if(!certificate) throw std::runtime_error("cannot write certificate");
            }
            ++stats.templates;
        }
    }
}

int main(int argc,char** argv) {
    if(argc!=2 && argc!=4 && argc!=5) return 2;
    m=std::stoi(argv[1]);
    if(m<27||m>36) return 2;
    int cap=2*m+76, total=m*m;
    int low=argc>2?std::stoi(argv[2]):234, high=argc>2?std::stoi(argv[3]):total/3;
    initialize_need(m);
    std::ofstream file;
    if(argc==5) {
        file.open(argv[4], std::ios::out | std::ios::binary);
        if(!file) throw std::runtime_error("cannot open certificate");
    }
    Totals stats;
    auto begin=std::chrono::steady_clock::now();
    for(int s=std::max(low,234);s<=std::min(high,total/3);++s) {
        auto a=triples(s,cap);
        for(int t=std::max(s,total-s-3*cap);2*t<=total-s;++t)
            cover_block(a,triples(t,cap),triples(total-s-t,cap),cap,stats,file);
    }
    double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-begin).count();
    std::printf("m=%d triple_min_sum=%d..%d profiles=%llu templates=%llu blocks=%llu seconds=%.3f\n",
        m,low,high,(unsigned long long)stats.profiles,(unsigned long long)stats.templates,
        (unsigned long long)stats.blocks,seconds);
}
