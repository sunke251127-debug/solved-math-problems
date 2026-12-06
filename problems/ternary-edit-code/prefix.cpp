// Enumerate a largest first-symbol section, then test every completion.
// g++ -std=c++17 -O3 -march=native prefix.cpp -o prefix
// prefix SECTION [TARGET=36] [SHARDS=1] [SHARD=0] [general|balanced|census]
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using U = uint64_t;
constexpr int max_n = 243;
using Bits = array<U,4>;
using Graph = array<Bits,max_n>;

void put(Bits &s, int i) { s[i/64] |= U(1) << (i%64); }
void drop(Bits &s, int i) { s[i/64] &= ~(U(1) << (i%64)); }
Bits both(Bits a, const Bits &b) {
    for (int k=0; k<4; ++k) a[k] &= b[k];
    return a;
}
Bits first_n(int n) {
    Bits s{};
    for (int i=0; i<n; ++i) put(s,i);
    return s;
}
int count_bits(const Bits &s) {
    int n=0;
    for (U w:s) n+=__builtin_popcountll(w);
    return n;
}

// Visit cliques of a specified cardinality. Callback true requests early exit.
template<class Callback>
bool cliques(const Graph &adj, Bits s, int need, vector<int> &path, Callback &visit) {
    if (need==0) return visit(path);
    if (count_bits(s)<need) return false;
    int order[max_n], color[max_n], length=0, colors=0;
    Bits left=s;
    while (left[0] || left[1] || left[2] || left[3]) {
        Bits available=left;
        ++colors;
        for (int block=0; block<4; ++block) while (available[block]) {
            int v=block*64+__builtin_ctzll(available[block]);
            drop(left,v);
            drop(available,v);
            for (int k=block; k<4; ++k) available[k] &= ~adj[v][k];
            order[length]=v;
            color[length++]=colors;
        }
    }
    for (int t=length-1; t>=0 && color[t]>=need; --t) {
        int v=order[t];
        path.push_back(v);
        if (cliques(adj,both(s,adj[v]),need-1,path,visit)) return true;
        path.pop_back();
        drop(s,v);
    }
    return false;
}

string word(int id, int length) {
    string s(length,'0');
    for (int j=length-1; j>=0; --j) { s[j]+=id%3; id/=3; }
    return s;
}
int encode(const string &s) {
    int id=0;
    for (char c:s) id=3*id+c-'0';
    return id;
}
int swapped(int v) {
    auto s=word(v,5);
    for (char &c:s) if (c!='0') c= (c=='1' ? '2' : '1');
    return encode(s);
}
struct Space {
    int size;
    vector<vector<unsigned char>> ok;
    explicit Space(int length) {
        size=1; for (int i=0; i<length; ++i) size*=3;
        vector<string> w(size);
        vector<vector<string>> dels(size);
        ok.assign(size,vector<unsigned char>(size));
        for (int i=0; i<size; ++i) {
            w[i]=word(i,length);
            for (int p=0; p<length; ++p)
                dels[i].push_back(w[i].substr(0,p)+w[i].substr(p+1));
        }
        for (int i=0; i<size; ++i) for (int j=0; j<i; ++j) {
            int d=0;
            for (int p=0; p<length; ++p) d+=w[i][p]!=w[j][p];
            if (d<3) continue;
            bool good=true;
            for (const auto &a:dels[i]) for (const auto &b:dels[j]) if (a==b) good=false;
            ok[i][j]=ok[j][i]=good;
        }
    }
};

Space five(5), six(6);
Graph four_adj{};
Bits cross_five[3][3][81]{};
Graph tail_adj{}, cross_six[3][3]{};
int section, target, shards, shard;
string mode;
U tails=0, representatives=0, tested=0;
vector<int> witness;

bool extend(vector<int> base) {
    ++tails;
    sort(base.begin(),base.end());
    vector<int> mirror;
    for (int v:base) mirror.push_back(swapped(v));
    sort(mirror.begin(),mirror.end());
    if (mirror<base) return false;
    if (representatives++ % shards != (unsigned)shard) return false;
    ++tested;
    if (mode=="census") return false;
    if (mode=="balanced") {
        // The three first-symbol sections must each contain exactly 12 words.
        // Within a section the compatibility graph on the tails is unchanged.
        Bits row1=first_n(243), row2=row1;
        for (int b:base) {
            row1=both(row1,cross_six[0][1][b]);
            row2=both(row2,cross_six[0][2][b]);
        }
        vector<int> p,q;
        auto use_row1=[&](const vector<int>& first) {
            Bits rest=row2;
            for (int i:first) rest=both(rest,cross_six[1][2][i]);
            auto use_row2=[&](const vector<int>& second) {
                witness=base;
                for (int i:first) witness.push_back(i+243);
                for (int j:second) witness.push_back(j+486);
                return true;
            };
            return cliques(tail_adj,rest,12,q,use_row2);
        };
        return cliques(tail_adj,row1,12,p,use_row1);
    }
    vector<int> pool;
    for (int v=243; v<729; ++v) {
        if (all_of(base.begin(),base.end(),[v](int b){return six.ok[b][v];})) pool.push_back(v);
    }
    if (pool.size()>max_n) throw logic_error("increase mask capacity");
    vector<int> degree(729);
    for (int a:pool) for (int b:pool) degree[a]+=six.ok[a][b];
    stable_sort(pool.begin(),pool.end(),[&](int a,int b){return degree[a]>degree[b];});
    Graph graph{};
    for (unsigned i=0; i<pool.size(); ++i) for (unsigned j=0; j<pool.size(); ++j)
        if (six.ok[pool[i]][pool[j]]) put(graph[i],j);
    vector<int> path;
    auto found=[&](const vector<int> &p) {
        witness=base;
        for (int v:p) witness.push_back(pool[v]);
        return true;
    };
    return cliques(graph,first_n(int(pool.size())),target-section,path,found);
}

// Break ties in section sizes by increasing leading symbol. The three
// subcodes of a five-letter tail have sizes a >= b >= c.
bool enumerate_tails() {
    array<int,3> symbols={0,1,2};
    do {
        auto [x,y,z]=symbols;
        for (int a=(section+2)/3; a<=7 && a<=section; ++a) {
            for (int b=(section-a+1)/2; b<=min(a,section-a); ++b) {
                int c=section-a-b;
                if ((a==b && x>y) || (b==c && y>z)) continue;
                vector<int> p,q,r;
                auto use_first=[&](const vector<int>& first) {
                    Bits ys=first_n(81), zs=ys;
                    for (int i:first) {
                        ys=both(ys,cross_five[x][y][i]);
                        zs=both(zs,cross_five[x][z][i]);
                    }
                    auto use_second=[&](const vector<int>& second) {
                        Bits last=zs;
                        for (int j:second) last=both(last,cross_five[y][z][j]);
                        auto use_third=[&](const vector<int>& third) {
                            vector<int> base;
                            for (int i:first) base.push_back(81*x+i);
                            for (int j:second) base.push_back(81*y+j);
                            for (int k:third) base.push_back(81*z+k);
                            return extend(base);
                        };
                        return cliques(four_adj,last,c,r,use_third);
                    };
                    return cliques(four_adj,ys,b,q,use_second);
                };
                if (cliques(four_adj,first_n(81),a,p,use_first)) return true;
            }
        }
    } while (next_permutation(symbols.begin(),symbols.end()));
    return false;
}

int main(int argc,char **argv) {
    if (argc<2 || argc>6) { cerr<<"prefix SECTION [TARGET] [SHARDS] [SHARD] [general|balanced|census]\n"; return 2; }
    section=stoi(argv[1]); target=argc>2?stoi(argv[2]):36;
    shards=argc>3?stoi(argv[3]):1; shard=argc>4?stoi(argv[4]):0;
    mode=argc>5?argv[5]:"general";
    if (mode!="general" && mode!="balanced" && mode!="census") return 2;
    if (mode=="balanced" && (section!=12 || target!=36)) return 2;
    if (section<12 || section>16 || (section==16 && mode!="census") ||
        target<=section || shards<=0 || shard<0 || shard>=shards) return 2;
    for (int i=0;i<243;++i) for (int j=0;j<243;++j) {
        if (five.ok[i][j]) put(tail_adj[i],j);
        for (int x=0;x<3;++x)
            if (five.ok[i][j]!=six.ok[243*x+i][243*x+j]) throw logic_error("six-letter prefix");
        for (int x=0;x<3;++x) for (int y=0;y<3;++y)
            if (six.ok[243*x+i][243*y+j]) put(cross_six[x][y][i],j);
    }
    for (int i=0; i<81; ++i) for (int j=0; j<81; ++j) {
        if (five.ok[i][j]) put(four_adj[i],j);
        for (int x=0;x<3;++x)
            if (five.ok[i][j]!=five.ok[81*x+i][81*x+j]) throw logic_error("five-letter prefix");
        for (int x=0; x<3; ++x) for (int y=0; y<3; ++y)
            if (five.ok[81*x+i][81*y+j]) put(cross_five[x][y][i],j);
    }
    // An eight-word four-letter section would invalidate the a <= 7 bound.
    vector<int> path;
    auto exists=[](const vector<int>&){return true;};
    if (cliques(four_adj,first_n(81),8,path,exists)) throw logic_error("four-letter bound");
    bool found=enumerate_tails();
    cout<<"section="<<section<<" target="<<target<<" shards="<<shards<<" shard="<<shard
        <<" tails="<<tails<<" representatives="<<representatives<<" tested="<<tested
        <<" mode="<<mode<<" result="<<(found?"FOUND":(mode=="census"?"COUNTED":"EXHAUSTED"))<<'\n';
    for (int v:witness) cout<<word(v,6)<<'\n';
}
