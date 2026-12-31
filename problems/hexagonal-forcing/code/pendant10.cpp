// Compare each rooted geometric cut with the incidence hidden behind it.
// A size and a point of attachment need not by themselves specify a cut.
// We also compare the actual adjacent terminal. All data are streamed.
#define HEX_BLOCKS_LIBRARY
#include "blocks.cpp"

namespace {
constexpr int N=84;
constexpr int alphabet[]={7,16,20,24,29,33,37,42,46,51,55,59,64,68,72,81};
constexpr int selected[]={2,7,16,24,29,33,37,42,51,64,68};
constexpr int dx[6]={1,0,-1,-1,0,1}, dy[6]={0,1,1,0,-1,-1};
static int grid[256][256];
int lookup(int x,int y){
    if(x<0||x>=256||y<0||y>=256) return -1;
    return grid[x][y]-1;
}
using Row=array<int,N>;
struct Range{
    int number=0, first[4]={}, frequencies[4]={};
    Row minimum{}, maximum{}, actual{}, low_at{}, high_at{};
    void add(int index, int sym, const Row &c, const Row &t){
        if(!frequencies[sym]++) first[sym]=index;
        for(int i=0;i<N;++i){
            if(!number||c[i]<minimum[i]){ minimum[i]=c[i]; low_at[i]=index; }
            if(!number||c[i]>maximum[i]){ maximum[i]=c[i]; high_at[i]=index; }
        }
        if(!number) actual=t;
        else assert(t==actual);
        for(int j:selected) assert(c[j]==t[j]);
        ++number;
    }
    void print(U key) const{
        cout<<key<<' '<<number;
        for(int f:frequencies) cout<<' '<<f;
        for(int i:first) cout<<' '<<i;
        for(const Row* r:{&actual,&minimum,&maximum,&low_at,&high_at})
            for(int v:*r) cout<<' '<<v;
        cout<<'\n';
    }
};
struct Node{
    int length=0,degree=0,next[12],at[12],size[12];
};
struct Shape{
    int x[N],y[N],deg[N]={},adj[N][6],disc[N],low[N],last[N],seq[N];
    int time=0, area[N],gate[N],n=0;
    Row cnt{},expected{};
    Node nodes[25];
    int mass(int v,int from,int depth) const{
        assert(depth<25);
        const Node& z=nodes[v];
        int s=z.length;
        for(int j=0;j<z.degree;++j)
            if(z.next[j]!=from) s+=mass(z.next[j],v,depth+1);
        return s;
    }
    // Identify the tree by the sorted (size, degree) multiset and the
    // leaf adjacency bit. The tree volumes are derived independently.
    U tree(const Graph &G){
        int table[V];
        fill_n(table,G.solver.n,-1);
        fill_n(area,N,-1);
        fill_n(gate,N,-1);
        for(int i=0;i<N;++i) if(G.terms[i]>=0){
            int& t=table[G.terms[i]];
            if(t<0)t=n++;
            gate[i]=t;
        }
        assert(n==20);
        for(int i=0;i<N;++i) if(gate[i]<0&&area[i]<0){
            assert(n<25);
            Node &b=nodes[n];
            int q[N],k=1;
            q[0]=i;area[i]=n;
            for(int j=0;j<k;++j){
                int p=q[j],seen[6],m=0;
                for(int d=0;d<deg[p];++d){
                    int u=adj[p][d],t=gate[u];
                    if(t<0){
                        if(area[u]<0){area[u]=n;q[k++]=u;}
                    }else if(find(seen,seen+m,t)==seen+m){
                        seen[m++]=t;
                        Node &z=nodes[t];
                        assert(b.degree<12&&z.degree<3);
                        b.next[b.degree]=t; b.at[b.degree++]=p;
                        z.next[z.degree++]=n;
                    }
                }
            }
            b.length=k+2*b.degree;
            ++n;
        }
        assert(mass(0,-1,0)==N);
        int tags[5],degree[25]={};
        for(int r=20;r<n;++r){
            Node &b=nodes[r];
            for(int j=0;j<b.degree;++j){
                int t=b.next[j];
                int h=2+mass(t,r,0);
                assert(h==2||find(begin(alphabet),end(alphabet),h)!=end(alphabet));
                ++expected[h];
                b.size[j]=h;
                degree[r]+=nodes[t].degree>=2;
            }
            assert(degree[r]>=1&&degree[r]<=4);
            tags[r-20]=8*(b.length-2*b.degree)+degree[r];
        }
        bool leaf=false;
        for(int t=0;t<20;++t){
            const Node &b=nodes[t];
            bool a=false,c=false;
            for(int j=0;j<b.degree;++j){
                int u=tags[b.next[j]-20];
                a|=u/8==5; c|=u==81;
            }
            leaf|=a&&c;
        }
        sort(tags,tags+(n-20));
        U key=0;
        for(int i=0;i<n-20;++i) key=256*key+tags[i];
        return key*2+leaf;
    }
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
        if(size<2) return;
        for(int i=0;i<deg[p];++i) {
            int u=adj[p][i];
            if(!inside(disc[u])) continue;
            for(int j=i+1;j<deg[p];++j) {
                int v=adj[p][j];
                if(inside(disc[v])) {
                    bool eligible=mouth(p,u,v);
                    // The component is uniquely determined by any one of its
                    // cells after deleting p. Mark the corresponding incidence.
                    if(area[p]>=0 && gate[u]>=0 && gate[u]==gate[v]){
                        Node &b=nodes[area[p]];
                        int slot=0;
                        while(slot<b.degree && b.next[slot]!=gate[u])++slot;
                        assert(slot<b.degree && b.at[slot]==p && b.size[slot]==size);
                        if(find(begin(selected),end(selected),size)!=end(selected)) assert(eligible);
                        b.size[slot]=0;
                    }
                    if(eligible){++cnt[size];return;}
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
            if(disc[u]!=end) assert(false && "noncontiguous child");
            end=last[u];
            if(low[u]<disc[p]) continue;
            skip[h++]=u;
            rest-=last[u]-disc[u];
            test(p,last[u]-disc[u],[&](int t){return disc[u]<=t && t<last[u];});
        }
        if(end!=last[p]) assert(false && "missing child");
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
            if(label || (!m && (r!=3 || (!(l%2) && !(h%2))))) assert(false && "unexpected symmetry");
            label=m ? 2+r%2 : 1;
        }
        return label;
    }
    U read(const unsigned char *buf, const Graph &G) {
        for(int i=0;i<N;++i) {
            x[i]=buf[2*i]; y[i]=buf[2*i+1];
            if(lookup(x[i],y[i])!=-1) assert(false && "duplicate");
            grid[x[i]][y[i]]=i+1;
        }
        for(int i=0;i<N;++i) {
            deg[i]=0; disc[i]=-1;
            for(int j=0;j<6;++j) {
                int u=lookup(x[i]+dx[j],y[i]+dy[j]);
                if(u>=0) adj[i][deg[i]++]=u;
            }
        }
        U key=tree(G);
        visit(0,-1);
        if(time!=N) assert(false && "disconnected");
        for(int i=0;i<N;++i) cuts(i);
        for(int r=20;r<n;++r)for(int j=0;j<nodes[r].degree;++j)
            assert(nodes[r].size[j]==0);
        int sym=symmetry();
        for(int i=0;i<N;++i) grid[x[i]][y[i]]=0;
        return key*4+sym;
    }
};

}
#ifndef HEX_PENDANT_LIBRARY
int main(){
#ifdef _WIN32
    _setmode(_fileno(stdin),_O_BINARY);
#endif
    ios::sync_with_stdio(false);cin.tie(nullptr);
    map<U,Range> book;
    unsigned char buf[2*N],prev[2*N];
    int i=0;
    while(cin.read(reinterpret_cast<char*>(buf),2*N)){
        canonical(N,buf);
        if(i) assert(lexicographical_compare(prev,prev+2*N,buf,buf+2*N));
        copy_n(buf,2*N,prev);
        Graph G;
        G.build(N,buf);
        assert(G.ns==10 && G.nt==10);
        G.profile();
        Shape A;
        U result=A.read(buf,G);
        G.clear();
        book[result/4].add(++i,result%4,A.cnt,A.expected);
    }
    assert(!cin.gcount()&&cin.eof());
    for(const auto& b:book) b.second.print(b.first);
    return cout.good()?0:1;
}
#endif
