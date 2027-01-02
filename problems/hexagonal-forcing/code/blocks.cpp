// Verify large catalogues from the coordinates, without using region tables.
// Tarjan biconnected components of the *condensation* are independent of
// how cells were assembled. Each boundary message keeps a bit and a flip flag.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <sstream>
#include <string>
#include <vector>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif
#ifdef NDEBUG
#error Keep assertions enabled in this verifier.
#endif

using namespace std;
using U=uint64_t;
using Cell=pair<int,int>;
static constexpr int V=512, H=240, SHIFT=512, SPACE=512*512, INF=5000;
inline U bit(int i){assert(i>=0&&i<64);return U(1)<<i;}
inline int wt(U x){return __builtin_popcountll(x);}
inline int low(U x){assert(x);return __builtin_ctzll(x);}
static U plusU(U a,U b){assert(b<=numeric_limits<U>::max()-a);return a+b;}
static U mulU(U a,U b){assert(!b||a<=numeric_limits<U>::max()/b);return a*b;}

struct Count{
    int cost=INF;
    U opt=0,total=0;
    static Count empty(){return Count{0,1,1};}
    Count add(int d)const{return Count{cost+d,opt,total};}
    Count times(Count b)const{
        if(!total||!b.total)return {};
        return Count{cost+b.cost,mulU(opt,b.opt),mulU(total,b.total)};
    }
    void merge(Count b){
        if(!b.total)return;
        total=plusU(total,b.total);
        if(b.cost<cost){cost=b.cost;opt=b.opt;}
        else if(b.cost==cost)opt=plusU(opt,b.opt);
    }
};
using Msg=array<array<Count,2>,2>;
struct Block{
    vector<int> ids;
    vector<Cell> arcs;
};

struct Solver{
    int n=0,num=0,disc[V],lo[V];
    vector<int> und[V],at[V];
    vector<Cell> st;
    vector<Block> bags;

    void split(int v,int parent){
        disc[v]=lo[v]=++num;
        for(int w:und[v]){
            if(w==parent)continue;
            if(!disc[w]){
                st.emplace_back(v,w);
                split(w,v);
                lo[v]=min(lo[v],lo[w]);
                if(lo[w]>=disc[v]){
                    int h=int(bags.size());
                    bags.emplace_back();
                    Block &B=bags.back();
                    while(true){
                        assert(st.size());
                        auto [a,b]=st.back();st.pop_back();
                        for(int u:{a,b})if(at[u].empty()||at[u].back()!=h){
                            at[u].push_back(h);B.ids.push_back(u);
                        }
                        // Vertices are numbered in decreasing topological order.
                        B.arcs.emplace_back(max(a,b),min(a,b));
                        if(a==v&&b==w)break;
                    }
                }
            }else if(disc[w]<disc[v]){
                st.emplace_back(v,w);
                lo[v]=min(lo[v],disc[w]);
            }
        }
    }
    Msg vertex(int v,int from){
        Msg X{};
        X[0][1]=X[1][1]=Count::empty();
        for(int b:at[v])if(b!=from){
            Msg Y=piece(b,v),Z{};
            for(int a:{0,1})for(int i:{0,1})for(int j:{0,1})
                Z[a][i&j].merge(X[a][i].times(Y[a][j]));
            X=Z;
        }
        return X;
    }

    Msg piece(int bi,int root){
        const Block &B=bags[bi];
        int r=int(B.ids.size()),idx[V];
        assert(r>=2&&r<=64);
        U full=r==64?~U(0):bit(r)-1;
        U up[64]={},down[64]={},privateMask=0;
        vector<pair<int,Msg>> children;
        for(int i=0;i<r;i++){
            int v=B.ids[i];
            idx[v]=i;
            if(v==root)continue;
            if(at[v].size()==1)privateMask|=bit(i);
            else{
                Msg T=vertex(v,bi),cost{};
                for(int a:{0,1})for(int f:{0,1})for(int j:{0,1})
                    cost[a][f].merge(T[a][j].add(j&f));
                children.emplace_back(i,cost);
            }
        }
        for(auto [u,v]:B.arcs)up[idx[u]]|=bit(idx[v]);
        for(int i=0;i<r;i++)for(int j=0;j<r;j++)if(up[j]&bit(i))up[j]|=up[i];
        for(int i=0;i<r;i++)for(U m=up[i];m;m&=m-1)down[low(m)]|=bit(i);
        int rootID=idx[root];
        Msg out{};
        auto visit=[&](auto&& go,U open,U one,U frozen)->void{
            if(open){
                int i=low(open);U s=bit(i);
                // A zero freezes its predecessors. A one freezes its successors.
                go(go,open&~(s|down[i]),one,frozen|down[i]);
                go(go,open&~(s|up[i]),one|s|up[i],frozen|up[i]);
            }else{
                U mobile=full&~frozen;
                Count v=Count::empty().add(wt(mobile&privateMask));
                for(auto& child:children){
                    int j=child.first;
                    v=v.times(child.second[(one>>j)&1][(mobile>>j)&1]);
                }
                out[(one>>rootID)&1][(mobile>>rootID)&1].merge(v);
            }
        };
        visit(visit,full,0,0);
        return out;
    }
    Count solve(){
        for(int i=0;i<n;i++)disc[i]=0;
        split(0,-1);
        assert(num==n&&st.empty());
        Msg X=vertex(0,-1);
        Count C;
        for(int a:{0,1})for(int i:{0,1})C.merge(X[a][i].add(i));
        assert(C.cost>=1&&C.cost<=n&&C.total>=C.opt&&C.opt);
        return C;
    }
};

static int pos(int x,int y){
    assert(x>=-200&&x<200&&y>=-200&&y<200);
    return (x+210)*SHIFT+y+210;
}
static constexpr int dir[6]={SHIFT,1,1-SHIFT,-SHIFT,-1,SHIFT-1};
static int cells[SPACE],black[SPACE],white[SPACE];
static int poslist[H],cverts[H][6];
struct Graph{
    int n=0,m=0,nb=0,nw=0,h,deg[V]={},edge[V][3];
    int mate[V],seen[V]={},rev[V],stamp=0;
    int df[V]={},lw[V],clock=0,sc[V],st[V],top=0;
    bool inside[V]={};
    int ns=0,nt=0,src[V],snk[V],terms[H]={};
    int neg=0,star=0;
    Solver solver;
    int fetch(int *tab,int p,int &counter){
        if(!tab[p])tab[p]=++counter;
        assert(counter<V);
        return tab[p]-1;
    }
    void link(int a,int b){
        for(int i=0;i<deg[a];i++)if(edge[a][i]==b)return;
        assert(deg[a]<3);
        edge[a][deg[a]++]=b;m++;
    }
    bool aug(int v){
        for(int i=deg[v]-1;i>=0;i--){
            int w=edge[v][i];
            if(seen[w]==stamp)continue;
            seen[w]=stamp;
            if(mate[w]<0||aug(mate[w])){
                mate[w]=v;rev[v]=w;return true;
            }
        }
        return false;
    }
    void tarjan(int v){
        df[v]=lw[v]=++clock;inside[v]=true;st[top++]=v;
        for(int j=0;j<deg[v];j++){
            int w=mate[edge[v][j]];
            if(!df[w]){
                tarjan(w);
                lw[v]=min(lw[v],lw[w]);
            }else if(inside[w])lw[v]=min(lw[v],df[w]);
        }
        if(lw[v]==df[v]){
            int w;
            do{w=st[--top];inside[w]=false;sc[w]=solver.n;}while(w!=v);
            solver.n++;
        }
    }
    void build(int sz,const unsigned char*in){
        h=sz;
        for(int i=0;i<h;i++){
            int p=pos(int(in[2*i]),int(in[2*i+1])-128);
            assert(!cells[p]);cells[p]=i+1;poslist[i]=p;
            // Three black and three white corners, interleaved on each face.
            int *c=cverts[i];
            c[0]=fetch(black,p,nb); c[2]=fetch(black,p-1,nb); c[4]=fetch(black,p-SHIFT,nb);
            c[1]=fetch(white,p+SHIFT-1,nw); c[3]=fetch(white,p-1,nw); c[5]=fetch(white,p,nw);
            for(int j=0;j<6;j+=2){link(c[j],c[j+1]);link(c[j],c[(j+5)%6]);}
        }
        int queue[H]={0},end=1;
        bool vis[H]={true};
        for(int i=0;i<end;i++)for(int d:dir){
            int u=cells[poslist[queue[i]]+d]-1;
            if(u>=0&&!vis[u]){vis[u]=true;queue[end++]=u;}
        }
        assert(end==h&&nb==nw&&nb+nw-m+h==1);
        n=nb;fill_n(mate,n,-1);
        for(int i=0;i<n;i++){++stamp;bool ok=aug(i);assert(ok);}
        for(int i=0;i<n;i++)if(!df[i])tarjan(i);
        int r=solver.n;
        fill_n(src,r,1);fill_n(snk,r,1);
        for(int i=0;i<n;i++)for(int j=0;j<deg[i];j++){
            int u=sc[i],v=sc[mate[edge[i][j]]];
            if(u==v)continue;
            assert(u>v);
            src[v]=snk[u]=0;
            auto& adj=solver.und[u];
            if(find(adj.begin(),adj.end(),v)==adj.end()){
                adj.push_back(v);
                solver.und[v].push_back(u);
            }
        }
        for(int u=0;u<r;u++){ns+=src[u];nt+=snk[u];}
    }
    void clear(){
        for(int i=0;i<h;i++){
            int p=poslist[i];cells[p]=0;
            black[p]=black[p-1]=black[p-SHIFT]=0;
            white[p]=white[p-1]=white[p+SHIFT-1]=0;
        }
    }

    vector<int> profile(){return observe([](int,int,int,const int*){});}

    // Optional audit visitor receives (terminal SCC, region, signed weight,
    // cell-to-region map). The decomposition does not consult a window test.
    template<class Report>
    vector<int> observe(Report report){
        int reg[H],size[V]={},contacts[V]={};
        fill_n(reg,h,-1);
        for(int i=0;i<h;i++){
            // Every optimal cell must have an exposed side (OuterLayer.lean).
            bool outer=false;
            for(int d:dir)if(!cells[poslist[i]+d]){outer=true;break;}
            assert(outer);
            int x=-1;bool pure=true;
            for(int j=0;j<6;j++){
                int w=cverts[i][j],v=sc[j%2?mate[w]:w];
                if(j&&x!=v)pure=false;
                x=v;
            }
            terms[i]=pure&&(src[x]||snk[x])?x:-1;
            if(terms[i]>=0)size[x]++;
        }
        int N=solver.n;
        vector<vector<int>> tree(N);
        vector<int> pat;
        for(int i=0;i<h;i++)if(terms[i]<0&&reg[i]<0){
            int R=int(tree.size());tree.emplace_back();
            int list[H],end=1;
            list[0]=i;reg[i]=R;
            for(int j=0;j<end;j++){
                int u=list[j],local[6],ct=0;
                for(int d:dir){
                    int v=cells[poslist[u]+d]-1;
                    if(v<0)continue;
                    int t=terms[v];
                    if(t<0){
                        if(reg[v]<0){reg[v]=R;list[end++]=v;}
                    }else if(find(local,local+ct,t)==local+ct){
                        local[ct++]=t;
                        assert(find(tree[R].begin(),tree[R].end(),t)==tree[R].end());
                        tree[R].push_back(t);tree[t].push_back(R);
                        contacts[t]++;
                    }
                }
            }
            int q=int(tree[R].size());
            assert(q>=2&&q<=12);
            pat.push_back(q==4&&end==5?0:q);
        }
        for(int i=0;i<N;i++)if(src[i]||snk[i]){
            assert(contacts[i]&&size[i]==2*contacts[i]&&contacts[i]<=3);
            if(contacts[i]==3)star++;
        }
        auto sum=[&](auto&& visit,int parent,int i)->int{
            int total=i<N?src[i]-snk[i]:0;
            for(int j:tree[i])if(j!=parent){
                int L=visit(visit,i,j);
                int w=i<N?(snk[i]-src[i])*L:(src[j]-snk[j])*L;
                assert(w>=-1&&w<=1);
                if(w<0)neg++;
                report(i<N?i:j,i<N?j:i,w,reg);
                total+=L;
            }
            return total;
        };
        assert(tree.size()>size_t(N)&&sum(sum,-1,N)==0);
        sort(pat.begin(),pat.end());
        return pat;
    }
};

// Independent check of data encoding: minimize range, then lexicographically
// minimize normalized points among the twelve lattice isometries.
static void canonical(int h,const unsigned char*in){
    int x[H],y[H],p[H],d[H];
    for(int i=0;i<h;i++){
        x[i]=int(in[2*i]);y[i]=int(in[2*i+1])-128;
        p[i]=256*x[i]+y[i];
        assert(i?(p[i-1]<p[i]):!p[i]);
    }
    for(int turn=0;turn<6;turn++){
        for(int mirror=0;mirror<=1;mirror++){
            int a=1000000,b=-1000000;
            for(int i=0;i<h;i++){
                int v=mirror?256*y[i]+x[i]:256*x[i]+y[i];
                d[i]=v;a=min(a,v);b=max(b,v);
            }
            assert(b-a>=p[h-1]);
            if(b-a==p[h-1]){
                for(int i=0;i<h;i++)d[i]-=a;
                sort(d,d+h);
                assert(!lexicographical_compare(d,d+h,p,p+h));
            }
        }
        for(int i=0;i<h;i++){int t=x[i]+y[i];x[i]=-y[i];y[i]=t;}
    }
}

#ifndef HEX_BLOCKS_LIBRARY
int main(int argc,char** argv){
#ifdef _WIN32
    _setmode(_fileno(stdin),_O_BINARY);
#endif
    ios::sync_with_stdio(false);cin.tie(nullptr);
    if(argc<3||argc>4)return 2;
    int h=stoi(argv[1]),k=stoi(argv[2]);
    assert(1<=h&&h<=H&&1<=k&&k<=50);
    vector<int> pattern;
    if(argc==4){
        istringstream P(argv[3]);int x;
        while(P>>x)pattern.push_back(x);
    }
    unsigned char buf[2*H],prev[2*H];
    U number=0;
    while(true){
        cin.read(reinterpret_cast<char*>(buf),2*h);
        if(!cin.gcount()){assert(cin.eof());break;}
        assert(cin.gcount()==2*h);
        if(!pattern.empty()){
            canonical(h,buf);
            if(number)assert(lexicographical_compare(prev,prev+2*h,buf,buf+2*h));
            copy_n(buf,2*h,prev);
        }
        number++;
        Graph G;
        G.build(h,buf);
        Count C=G.solver.solve();
        if(!pattern.empty()){
            assert(C.cost==k&&G.ns==k&&G.nt==k);
            auto Q=G.profile();
            assert(Q==pattern);
        }
        cout<<2*G.n<<' '<<G.m<<' '<<G.solver.n<<' '<<G.ns<<' '<<G.nt<<' '<<C.cost<<' '
            <<C.total<<' '<<C.opt<<' '<<G.star<<' '<<G.neg<<'\n';
        G.clear();
    }
}
#endif
