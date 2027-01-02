// One global window scan and one DFS on the hexagon centres.
// The optional "audit" mode constructs the matching and region tree only
// AFTER the entire geometric result has been computed.
#define HEX_PENDANT_LIBRARY
#include "pendant10.cpp"
#include "window_masks.hpp"

namespace {
struct Anchor {
    int seed, pin, volume;
};
struct IndexedSides {
    int n, timer=0;
    int parent[H], enter[H], leave[H], link[H], remain[H];
    int roots[H], room_count=0, used=0;
    Anchor incidences[H];
    array<int,H> counts{};

    // enter/leave give half-open DFS intervals. A child is cut off at v iff
    // no edge from its subtree leads to a strict ancestor of v.
    void traverse(int v,int prev){
        parent[v]=prev;
        enter[v]=link[v]=timer++;
        remain[v]=n-1;
        for(int d:dir) {
            int u=cells[poslist[v]+d]-1;
            if(u<0 || u==prev) continue;
            if(enter[u]<0){
                traverse(u,v);
                link[v]=min(link[v],link[u]);
                if(link[u]>=enter[v])
                    remain[v]-=leave[u]-enter[u];
            }else link[v]=min(link[v],enter[u]);
        }
        leave[v]=timer;
        assert(remain[v]>=0 && (prev>=0 || remain[v]==0));
    }
    int size_at(int p,int seed) const {
        assert(p!=seed);
        // Only the six neighbours of p need be inspected. The seed may
        // be any cell of the detected window, even far from the pin.
        for(int d:dir){
            int u=cells[poslist[p]+d]-1;
            if(u>=0 && parent[u]==p && link[u]>=enter[p] &&
               enter[u]<=enter[seed] && enter[seed]<leave[u])
                return leave[u]-enter[u];
        }
        assert(remain[p]>0);
        return remain[p];
    }
    void read(int h, const unsigned char *buf){
        assert(h>0 && h<=H && timer==0);
        n=h;
        for(int i=0;i<n;++i){
            int p=pos(buf[2*i],int(buf[2*i+1])-128);
            assert(cells[p]==0);
            poslist[i]=p;
            cells[p]=i+1;
            enter[i]=roots[i]=-1;
        }
        traverse(0,-1);
        assert(timer==n);
        for(int i=0;i<n;++i){
            int p=poslist[i],bits=0;
            for(int j=0;j<6;++j)
                if(cells[p+dir[j]]) bits|=1<<j;
            for(const auto& t:trial[bits]) if(t.match(p)){
                ++room_count;
                assert(find(t.body.begin(),t.body.end(),0)!=t.body.end());
                for(int d:t.body){
                    int v=cells[p+d]-1;
                    assert(v>=0 && roots[v]<0);
                    roots[v]=i;
                }
                for(int d:t.positive){
                    if(find(t.body.begin(),t.body.end(),d)!=t.body.end()) continue;
                    int q=cells[p+d]-1;
                    assert(q>=0 && used<H);
                    int vol=size_at(q,i);
                    assert(vol>=int(t.body.size()) && vol<n);
                    for(int v:t.body) assert(size_at(q,cells[p+v]-1)==vol);
                    incidences[used++]={i,q,vol};
                    ++counts[vol];
                }
            }
        }
        for(int i=0;i<n;++i)cells[poslist[i]]=0;
        for(int i=0;i<used;++i)assert(roots[incidences[i].pin]<0);
    }

    // Independent SCC decomposition, pin identity and tree sum for each
    // ordered incidence. The old raw deletion heuristic is not used.
    U audit(const unsigned char *buf) const {
        assert(n==N && room_count==20);
        Graph G;
        G.build(N,buf);
        assert(G.ns==10 && G.nt==10);
        G.profile();
        Shape b;
        for(int i=0;i<N;++i){
            b.x[i]=buf[2*i]; b.y[i]=buf[2*i+1];
            for(int d:dir){
                int j=cells[poslist[i]+d]-1;
                if(j>=0)b.adj[i][b.deg[i]++]=j;
            }
        }
        U id=b.tree(G);
        int image[20];
        fill_n(image,20,-1);
        for(int i=0;i<N;++i) {
            int r=b.gate[i];
            if(r<0){assert(roots[i]<0);continue;}
            assert(roots[i]>=0 && b.gate[roots[i]]==r);
            if(image[r]<0)image[r]=roots[i];
            assert(image[r]==roots[i]);
        }
        for(int i=0;i<used;++i){
            auto z=incidences[i];
            assert(b.area[z.pin]>=20);
            Node &area=b.nodes[b.area[z.pin]];
            int t=b.gate[z.seed];
            assert(t>=0);
            int j=0;
            while(j<area.degree && area.next[j]!=t) ++j;
            assert(j<area.degree && area.at[j]==z.pin && area.size[j]==z.volume);
            area.size[j]=0;
        }
        for(int i=20;i<b.n;++i)
            for(int j=0;j<b.nodes[i].degree;++j) assert(b.nodes[i].size[j]==0);
        assert(equal(b.expected.begin(),b.expected.end(),counts.begin()));
        G.clear();
        return id;
    }
};
struct Summary{
    int number=0,first=0,volume=0;
    array<int,H> row{};
};
}

#ifndef HEX_SIDE_LIBRARY
int main(int argc,char **argv){
#ifdef _WIN32
    _setmode(_fileno(stdin),_O_BINARY);
#endif
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    if(argc!=2)return 2;
    bool audit=string(argv[1])=="audit";
    int h=audit?N:stoi(argv[1]);
    if(h<=0||h>H)return 2;
    load();
    map<U,Summary> result;
    unsigned char buf[2*H];
    int row=0;
    while(cin.read(reinterpret_cast<char*>(buf),2*h)){
        ++row;
        IndexedSides s;
        s.read(h,buf);
        if(audit){
            canonical(h,buf);
            U id=s.audit(buf);
            auto &b=result[id];
            if(!b.number++){b.row=s.counts;b.first=row;}
            assert(b.row==s.counts);
            b.volume+=s.used;
        }else{
            cout<<s.used;
            for(int i=0;i<s.used;++i){
                auto z=s.incidences[i];
                cout<<' '<<z.seed<<' '<<z.pin<<' '<<z.volume;
            }
            cout<<'\n';
        }
    }
    assert(!cin.gcount() && cin.eof());
    for(const auto& r:result){
        const Summary &b=r.second;
        cout<<r.first<<' '<<b.number<<' '<<b.first<<' '<<b.volume;
        for(int j=0;j<h;++j)cout<<' '<<b.row[j];
        cout<<'\n';
    }
    return cout.good()?0:1;
}
#endif
