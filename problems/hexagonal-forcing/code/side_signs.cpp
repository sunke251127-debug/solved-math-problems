// Infer the complete weighted incidence tree from the cell coordinates.
// For the archive audit, match each recovered signed edge against the
// independent source/sink balance computed by blocks.cpp.
#define HEX_SIDE_LIBRARY
#include "side_index.cpp"

namespace {
int stamp(int m) { assert(m>=2); return 8*(m-2)%35; }

struct Signs : IndexedSides {
    int part[H], length[H]={}, arity[H]={}, weight[H];
    int odd[H]={}, seen[H]={};
    int areas=0, loss=0, triples=0, simple=0, zero=0, defect=0;
    void infer(int h,const unsigned char *buf){
        read(h,buf);
        for(int i=0;i<n;++i) {
            cells[poslist[i]]=i+1;
            part[i]=-1;
        }
        for(int p=0;p<n;++p) if(roots[p]<0 && part[p]<0){
            int q[H],end=1;
            q[0]=p;part[p]=areas;
            for(int i=0;i<end;++i) for(int step:dir){
                int x=cells[poslist[q[i]]+step]-1;
                if(x>=0 && roots[x]<0 && part[x]<0){
                    q[end++]=x;part[x]=areas;
                }
            }
            length[areas++]=end;
        }
        for(int i=0;i<n;++i) cells[poslist[i]]=0;
        for(int i=0;i<used;++i){
            auto z=incidences[i];
            ++arity[z.seed];
            odd[z.seed]+=stamp(z.volume)%2;
        }
        int degree[H]={};
        for(int i=0;i<used;++i){
            auto z=incidences[i];
            int a=part[z.pin],t=z.seed;
            assert(a>=0 && a<areas && arity[t]<=3);
            ++degree[a];
            int w=stamp(z.volume)%2 ? 0 :
                arity[t]==3 && !odd[t] && length[a]==5 ? -1 : 1;
            weight[i]=w;
            loss+=w<0;
            zero+=w==0;
        }
        assert(used+1==areas+room_count);
        for(int i=0;i<n;++i){
            triples+=arity[i]==3;
            simple+=arity[i]==1;
        }
        for(int i=0;i<areas;++i)defect+=2*length[i]+10-5*degree[i];
    }
    void cross(const unsigned char *buf,int k){
        Graph g;
        g.build(n,buf);
        assert(g.ns==k && g.nt==k && room_count==2*k);
        int seed[V], region[H], rings[H]={}, cellnum[H]={};
        fill_n(seed,V,-1);fill_n(region,H,-1);
        for(int i=0;i<used;++i){
            auto z=incidences[i];
            assert(stamp(z.volume)<=2*((k-3)%4)+1);
            ++rings[z.seed];
        }
        int id[H],next[H];
        fill_n(id,n,-1);
        for(int i=0;i<used;++i){
            int s=incidences[i].seed;
            next[i]=id[s];
            id[s]=i;
        }
        int hits=0;
        auto visit=[&](int term,int area,int value,const int *reg){
            // Region indices are consecutive starting at g.solver.n.
            int r=area-g.solver.n;
            assert(r>=0 && r<areas && seed[term]>=0);
            int ix=id[seed[term]];
            while(ix>=0 && reg[incidences[ix].pin]!=area)ix=next[ix];
            assert(ix>=0 && !seen[ix] && value==weight[ix]);
            seen[ix]=1;++hits;
            int a=part[incidences[ix].pin];
            if(region[r]<0) region[r]=a;
            assert(region[r]==a);
        };
        // The SCC labels for the six vertices give an inverse index from
        // terminal number to window before the signed-edge callbacks fire.
        for(int i=0;i<n;++i){
            int sc=g.sc[cverts[i][0]];
            bool all=true;
            for(int j=1;j<6;++j) {
                int w=cverts[i][j];
                if(g.sc[j%2?g.mate[w]:w]!=sc)all=false;
            }
            if(!all || !(g.src[sc] || g.snk[sc])) {assert(roots[i]<0);continue;}
            assert(roots[i]>=0);
            if(seed[sc]<0) seed[sc]=roots[i];
            assert(seed[sc]==roots[i]);
            ++cellnum[roots[i]];
        }
        auto q=g.observe(visit);
        assert(int(q.size())==areas && hits==used);
        for(int i=0;i<n;++i)assert(2*rings[i]==cellnum[i]);
        for(int i=0;i<areas;++i)assert(region[i]>=0);
        assert(g.neg==loss && g.star==triples && counts[2]==simple);
        assert(used-zero==2*k+2*loss && used==2*k+2*((k-3)/4)+defect);
        g.clear();
    }
};
using Key = array<int,H+4>;
}

int main(int argc,char **argv){
#ifdef _WIN32
    _setmode(_fileno(stdin),_O_BINARY);
#endif
    ios::sync_with_stdio(false);cin.tie(nullptr);
    if(argc!=3)return 2;
    int k=stoi(argv[1]),h=stoi(argv[2]);
    assert(3<=k && 0<h && h<=H);
    load();
    map<Key,pair<int,int>> result;
    unsigned char buf[2*H];
    int row=0;
    while(cin.read(reinterpret_cast<char*>(buf),2*h)){
        if(!row++)canonical(h,buf);
        Signs a;
        a.infer(h,buf);
        a.cross(buf,k);
        Key data{a.defect,a.loss,a.triples,a.zero};
        copy_n(a.counts.begin(),h,data.begin()+4);
        auto &p=result[data];
        if(!p.first++)p.second=row;
    }
    assert(!cin.gcount() && cin.eof());
    for(const auto& pair:result){
        for(int i=0;i<h+4;++i)cout<<pair.first[i]<<' ';
        cout<<pair.second.first<<' '<<pair.second.second<<'\n';
    }
    return cout.good()?0:1;
}
