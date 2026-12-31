// Independent geometry-only pass over 101-cell shapes. Read raw 202-byte
// records. Each output row has counts for 24, 33, 37, 46, the size remaining
// after all 24/37/46 cuts, and the exact stabilizer in the honeycomb lattice.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <utility>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif
using namespace std;
constexpr int N=101;
constexpr int sizes[4]={24,33,37,46};
constexpr int dx[6]={1,0,-1,-1,0,1}, dy[6]={0,1,1,0,-1,-1};
static int table[256][256];
static long long item=0;
[[noreturn]] void fail(const char *s) {
    cerr<<"record "<<item<<" "<<s<<'\n'; exit(2);
}
int lookup(int x,int y) {
    if (x<0 || x>=256 || y<0 || y>=256) return -1;
    return table[x][y]-1;
}

struct Shape {
    int x[N],y[N],deg[N],adj[N][6],disc[N],low[N],last[N],seq[N];
    int time=0,cnt[4]={};
    bool taken[N]={};
    void visit(int v,int parent) {
        seq[time]=v;
        low[v]=disc[v]=time++;
        for (int i=0;i<deg[v];++i) {
            int u=adj[v][i];
            if (u==parent) continue;
            if (disc[u]<0) {
                visit(u,v);
                low[v]=min(low[v],low[u]);
            } else low[v]=min(low[v],disc[u]);
        }
        last[v]=time;
    }
    // All neighbours of a point in a component of A - p, except p itself,
    // belong to this same component. Test EndAt and common neighbours.
    bool mouth(int p,int u,int v) const {
        bool a=true,b=true;
        for(int i=0;i<deg[u];++i) {
            int z=adj[u][i];
            if(z==p) continue;
            if(z!=v) a=false;
            for(int j=0;j<deg[v];++j) if(adj[v][j]==z) return true;
        }
        for(int i=0;i<deg[v];++i) if(adj[v][i]!=p && adj[v][i]!=u) b=false;
        return a||b;
    }
    template<class Inside> void test(int p,int size,Inside inside) {
        int k=0;
        while(k<4 && size!=sizes[k]) ++k;
        if(k==4) return;
        for(int i=0;i<deg[p];++i) {
            int u=adj[p][i];
            if(!inside(disc[u])) continue;
            for(int j=i+1;j<deg[p];++j) {
                int v=adj[p][j];
                if(inside(disc[v]) && mouth(p,u,v)) {
                    ++cnt[k];
                    if(size!=33)
                        for(int t=0;t<N;++t) if(inside(t)) taken[seq[t]]=true;
                    return;
                }
            }
        }
    }
    void cuts(int p) {
        // Every separated DFS child is one component. All remaining
        // vertices except p form the parent component if it is nonempty.
        int skip[6],h=0,rest=N-1,end=disc[p]+1;
        for(int j=0;j<deg[p];++j) {
            int u=adj[p][j];
            if(disc[u]<end || disc[u]>=last[p]) continue;
            // Tree children occur in adjacency order during DFS.
            if(disc[u]!=end) fail("noncontiguous child");
            end=last[u];
            if(low[u]<disc[p]) continue;
            skip[h++]=u;
            rest-=last[u]-disc[u];
            test(p,last[u]-disc[u],[&](int t){return disc[u]<=t && t<last[u];});
        }
        if(end!=last[p]) fail("missing child");
        test(p,rest,[&](int t){
            if(t==disc[p]) return false;
            for(int i=0;i<h;++i)
                if(disc[skip[i]]<=t && t<last[skip[i]]) return false;
            return true;
        });
    }
    static pair<int,int> act(int a,int b,int m,int r) {
        if(m) swap(a,b);
        for(int j=0;j<r;++j) {
            int c=-b;
            b=a+b; a=c;
        }
        return {a,b};
    }
    int symmetry() const {
        int a=0,b=0,label=0;
        for(int i=0;i<N;++i) {a+=x[i]; b+=y[i];}
        for(int m=0;m<2;++m) for(int r=!m;r<6;++r) {
            auto [s,t]=act(a,b,m,r);
            if((a-s)%N || (b-t)%N) continue;
            int l=(a-s)/N,h=(b-t)/N;
            bool ok=true;
            for(int j=0;j<N;++j) {
                auto [e,f]=act(x[j],y[j],m,r);
                if(lookup(l+e,h+f)<0) {ok=false;break;}
            }
            if(!ok) continue;
            if(label || (!m && (r!=3 || l%2 || h%2))) fail("unexpected symmetry");
            label=m ? 2+r%2 : 1;
        }
        return label;
    }
    void read(const unsigned char *buf) {
        for(int i=0;i<N;++i) {
            x[i]=buf[2*i]; y[i]=buf[2*i+1];
            if(lookup(x[i],y[i])!=-1) fail("duplicate");
            table[x[i]][y[i]]=i+1;
        }
        for(int i=0;i<N;++i) {
            deg[i]=0; disc[i]=-1;
            for(int j=0;j<6;++j) {
                int u=lookup(x[i]+dx[j],y[i]+dy[j]);
                if(u>=0) adj[i][deg[i]++]=u;
            }
        }
        visit(0,-1);
        if(time!=N) fail("disconnected");
        for(int i=0;i<N;++i) cuts(i);
        for(int k:cnt) cout<<k<<' ';
        cout<<count(taken,taken+N,false)<<' '<<symmetry()<<'\n';
        for(int i=0;i<N;++i) table[x[i]][y[i]]=0;
    }
};

int main() {
#ifdef _WIN32
    _setmode(_fileno(stdin), _O_BINARY);
#endif
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    unsigned char buf[2*N];
    while(cin.read(reinterpret_cast<char*>(buf),2*N)) {
        ++item;
        Shape A;
        A.read(buf);
    }
    if(cin.gcount() || !cin.eof()) fail("truncated input");
    return cout.good()?0:1;
}
