// Search balanced 3-by-3 endpoint profiles by filling their nine cells.
// g++ -O3 -std=c++17 symmetry_balanced.cpp -o symmetry_balanced
// symmetry_balanced MAXCELL [SHARDS SHARD]
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U = uint64_t;
struct Bits { U lo=0, hi=0; };
Bits intersect(Bits a, Bits b) { return {a.lo & b.lo, a.hi & b.hi}; }
int count(Bits a) { return __builtin_popcountll(a.lo) + __builtin_popcountll(a.hi); }
int pop(Bits &a) {
    if (a.lo) { int i=__builtin_ctzll(a.lo); a.lo &= a.lo-1; return i; }
    int i=__builtin_ctzll(a.hi); a.hi &= a.hi-1; return 64+i;
}
void put(Bits &a, int i) {
    if (i<64) a.lo |= U(1)<<i; else a.hi |= U(1)<<(i-64);
}
using Profile = array<int,9>;
using Pools = array<Bits,9>;
Bits compatible[9][81][9], within[81];
array<string,9*81> words;
set<Profile> profiles;
U nodes=0, anchors=0;
int shard_count=1, shard=0;
vector<string> partial;
array<array<int,81>,12> mid_image;
array<array<int,9>,12> cell_image;
vector<int> stabilizers;
vector<int> anchor_values;
int fixed_cell;
U accepted_anchors=0;

void graph() {
    array<array<int,6>,729> deletions{};
    for(int cell=0;cell<9;++cell) for(int mid=0;mid<81;++mid) {
        int id=81*cell+mid,t=mid;
        string s(6,'0');
        s[0]+=cell/3; s[5]+=cell%3;
        for(int i=4;i>=1;--i){s[i]+=t%3;t/=3;}
        words[id]=s;
        for(int i=0;i<6;++i){
            int e=0;
            for(int j=0;j<6;++j) if(i!=j) e=3*e+s[j]-'0';
            deletions[id][i]=e;
        }
    }
    int bad=0;
    for(int a=0;a<729;++a) for(int b=a+1;b<729;++b) {
        int h=0; for(int i=0;i<6;++i)h+=words[a][i]!=words[b][i];
        bool ok=h>=3;
        if(ok) for(int i:deletions[a]) for(int j:deletions[b]) if(i==j)ok=false;
        if(ok){put(compatible[a/81][a%81][b/81],b%81);put(compatible[b/81][b%81][a/81],a%81);}
        else ++bad;
    }
    if(bad!=33834)throw logic_error("graph error");
    for(int i=0;i<81;++i) {
        within[i]=compatible[0][i][0];
        for(int c=1;c<9;++c) {
            Bits b=compatible[c][i][c];
            if(b.lo!=within[i].lo||b.hi!=within[i].hi)throw logic_error("within-cell graph error");
        }
    }
    array<int,3> p{0,1,2};int g=0;
    do{for(int rev=0;rev<2;++rev,++g){
        for(int c=0;c<9;++c)
            cell_image[g][c]=rev?3*p[c%3]+p[c/3]:3*p[c/3]+p[c%3];
        for(int mid=0;mid<81;++mid){
            string s=words[mid].substr(1,4);
            if(rev)reverse(s.begin(),s.end());
            int v=0;for(char ch:s)v=3*v+p[ch-'0'];
            mid_image[g][mid]=v;
        }
    }}while(next_permutation(p.begin(),p.end()));
}

Profile canonical(const Profile &m) {
    Profile best=m;
    array<int,3> p{0,1,2};
    do{
        Profile s,t;
        for(int i=0;i<3;++i)for(int j=0;j<3;++j){
            s[3*p[i]+p[j]]=m[3*i+j];t[3*p[j]+p[i]]=m[3*i+j];
        }
        best=min(best,min(s,t));
    }while(next_permutation(p.begin(),p.end()));
    return best;
}

// Count admissible choices, stopping once the choice cannot improve the best
// branching variable. Lists are in increasing word order inside each cell.
int options(Bits pool,int k,int cap) {
    if(!k)return 1;
    int n=count(pool),total=0;
    if(k==1)return min(n,cap);
    while(n-->=k) {
        int v=pop(pool);
        total+=options(intersect(pool,within[v]),k-1,cap-total);
        if(total>=cap) break;
    }
    return total;
}
bool pair_possible(Bits a,int ka,int ca,Bits b,int kb,int cb) {
    if(count(b)<kb)return false;
    if(!ka)return options(b,kb,1)>0;
    int n=count(a);
    while(n-->=ka){
        int v=pop(a);
        if(pair_possible(intersect(a,within[v]),ka-1,ca,intersect(b,compatible[ca][v][cb]),kb,cb))
            return true;
    }
    return false;
}
bool line_possible(Bits a,int ka,int ca,Bits b,int kb,int cb,Bits c,int kc,int cc){
    if(count(b)<kb||count(c)<kc)return false;
    if(!ka)return pair_possible(b,kb,cb,c,kc,cc);
    int n=count(a);
    while(n-->=ka){
        int v=pop(a);
        if(line_possible(intersect(a,within[v]),ka-1,ca,intersect(b,compatible[ca][v][cb]),kb,cb,
                         intersect(c,compatible[ca][v][cc]),kc,cc))return true;
    }
    return false;
}
bool fill(Pools pools,const Profile &m,int pending);
bool choose(Bits tail,int need,int c,Pools pools,const Profile &m,int rest,bool first,vector<int>& selected) {
    if(!need) {
        if(first && (anchors++ % shard_count != unsigned(shard))) return false;
        if(first)anchor_values=selected;
        for(int g:stabilizers)if(cell_image[g][c]==fixed_cell){
            vector<int> transformed;
            for(int v:selected)transformed.push_back(mid_image[g][v]);
            sort(transformed.begin(),transformed.end());
            if(transformed<anchor_values)return false;
        }
        if(first)++accepted_anchors;
        return fill(pools,m,rest);
    }
    int n=count(tail);
    while(n-->=need) {
        int v=pop(tail);
        Pools next=pools;
        int r=rest;
        while(r){
            int j=__builtin_ctz(r); r&=r-1;
            next[j]=intersect(pools[j],compatible[c][v][j]);
        }
        partial.push_back(words[81*c+v]);
        selected.push_back(v);
        if(choose(intersect(tail,within[v]),need-1,c,next,m,rest,first,selected))return true;
        selected.pop_back();
        partial.pop_back();
    }
    return false;
}
bool fill(Pools pools,const Profile &m,int pending) {
    ++nodes;
    if(!pending)return true;
    int best=-1;
    if(partial.empty()){
        best=int(max_element(m.begin(),m.end())-m.begin());
        fixed_cell=best;
        stabilizers.clear();
        for(int g=1;g<12;++g){
            bool same=true;
            for(int c=0;c<9;++c)if(m[c]!=m[cell_image[g][c]])same=false;
            if(same)stabilizers.push_back(g);
        }
    }else{
        int best_count=250;
        array<int,9> counts{};
        for(int j=0;j<9;++j)if(pending&(1<<j)){
            int k=options(pools[j],m[j],best_count);
            if(!k)return false;
            counts[j]=k;
            if(best<0||k<best_count){best=j;best_count=k;}
        }
        // A partially filled row or column with just two cells left
        // needs an internally compatible completion in both cells at once.
        constexpr int lines[]={7,56,448,73,146,292};
        for(int line:lines){
            int pair=pending & line;
            if(__builtin_popcount(unsigned(pair))!=2)continue;
            int i=__builtin_ctz(pair);
            int j=__builtin_ctz(pair & (pair-1));
            if(counts[i]>counts[j])swap(i,j);
            if(!pair_possible(pools[i],m[i],i,pools[j],m[j],j))return false;
        }
        if(partial.size()>=7)for(int line:lines)if((pending&line)==line){
            array<int,3> cells;
            for(int j=0;j<3;++j){cells[j]=__builtin_ctz(line);line&=line-1;}
            sort(cells.begin(),cells.end(),[&](int i,int j){return counts[i]<counts[j];});
            auto [a,b,c]=cells;
            if(count(pools[a])+count(pools[b])+count(pools[c])<=85 &&
               !line_possible(pools[a],m[a],a,pools[b],m[b],b,pools[c],m[c],c))return false;
        }
    }
    vector<int> selected;selected.reserve(7);
    return choose(pools[best],m[best],best,pools,m,pending^(1<<best),partial.empty(),selected);
}
int main(int argc,char **argv) {
    // Positive control: preserve a supplied code's cell sizes and search the
    // union of its images under the stabilizer of that cell-size matrix.
    if(argc==3 && string(argv[1])=="--check"){
        graph();ifstream in(argv[2]);string w;vector<int> ids;Profile m{};Pools pools{};
        if(!in)throw runtime_error("cannot open input code");
        while(in>>w){
            auto pos=find(words.begin(),words.end(),w);
            if(pos==words.end())throw runtime_error("unknown word");
            int id=int(pos-words.begin());
            for(int a:ids){
                Bits b=compatible[id/81][id%81][a/81],bit{};
                put(bit,a%81);if(count(intersect(b,bit))!=1)throw runtime_error("invalid code");
            }
            ids.push_back(id);++m[id/81];
        }
        if(ids.empty())throw runtime_error("empty input code");
        for(int g=0;g<12;++g){
            bool keep=true;for(int c=0;c<9;++c)keep&=m[c]==m[cell_image[g][c]];
            if(keep)for(int a:ids)put(pools[cell_image[g][a/81]],mid_image[g][a%81]);
        }
        int pending=0;for(int c=0;c<9;++c)if(m[c])pending|=1<<c;
        if(!fill(pools,m,pending)||partial.size()!=ids.size())throw logic_error("positive control failed");
        cout<<"positive_control="<<partial.size()<<" words recovered"<<endl;
        return 0;
    }
    if(argc!=2 && argc!=4){cerr<<"Usage: symmetry_balanced MAXCELL [SHARDS SHARD]\n";return 2;}
    int cap=stoi(argv[1]);
    if(argc==4){shard_count=stoi(argv[2]);shard=stoi(argv[3]);}
    if(cap<4||cap>7||shard<0||shard>=shard_count)return 2;
    graph();
    int raw=0;
    for(int a=0;a<=cap;++a)for(int b=0;b<=cap;++b)
    for(int c=0;c<=cap;++c)for(int d=0;d<=cap;++d) {
        Profile m{a,b,12-a-b,c,d,12-c-d,12-a-c,12-b-d,a+b+c+d-12};
        if(*min_element(m.begin(),m.end())<0||*max_element(m.begin(),m.end())!=cap)continue;
        ++raw;profiles.insert(canonical(m));
    }
    cout<<"max_cell="<<cap<<" profiles="<<raw<<" classes="<<profiles.size()<<endl;
    Pools all;all.fill({~U(0),(U(1)<<17)-1});
    int finished=0;
    for(const auto &m:profiles) {
        int pending=0;
        for(int i=0;i<9;++i)if(m[i])pending|=1<<i;
        if(fill(all,m,pending)){
            cout<<"FOUND "<<partial.size()<<endl;
            for(const auto &w:partial)cout<<w<<'\n';
            return 0;
        }
        ++finished;
        if(finished%10==0)cout<<"finished="<<finished<<" nodes="<<nodes<<endl;
    }
    cout<<"EXHAUSTED max_cell="<<cap<<" shards="<<shard_count<<" shard="<<shard
        <<" anchors="<<anchors<<" accepted_anchors="<<accepted_anchors<<" nodes="<<nodes<<endl;
}
