// Exhaustive benzenoid enumeration through 14 cells. C++17, standard library.
// All connected sets up to translation are generated, including intermediate holes.
// Symmetry tests, graph construction, matching and optimum enumeration are local.
// Output: CSV on stdout, hard cases as coordinates on stderr (redirect to a file).
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Mask = std::uint64_t;
constexpr int max_h = 14;
constexpr int max_v = 4*max_h+2;
constexpr int B=64, O=32*B+32, Z=B*B;
constexpr int step[6]={1,B,B-1,-1,-B,1-B};
constexpr int VX=144, VO=72*VX+72, VZ=144*144;
constexpr int dv[]={2*VX,1+VX,1-VX,-2*VX,-1-VX,-1+VX};
inline Mask bit(int x){return Mask(1)<<x;}
inline int first(Mask m){
    assert(m!=0);
#if defined(__GNUC__) || defined(__clang__)
    return __builtin_ctzll(m);
#else
    int i=0;
    while(!(m&1)) {m>>=1;++i;}
    return i;
#endif
}

struct Stats {
    long long fixed=0, disks=0, free_count=0, perfect=0, f0=0, f1=0, f2=0, perfect_f2=0;
};
Stats counts[max_h+1];
bool emit_small_perfect=false; // optional geometry tests, only for h<=10
int cells[max_h+1], fringe[6*max_h+6], target;
bool known[Z], chosen[Z];
int tx[Z][12], centres[Z], ids[VZ];
int q(int z){return z%B-32;}
int r(int z){return z/B-32;}
void init(){
    for(int z=0;z<Z;z++){
        int a=q(z), b=r(z);
        centres[z]=VO+(2*a+b)+3*b*VX;
        for(int k=0;k<6;k++){
            tx[z][2*k]=a+b*B;
            tx[z][2*k+1]=b+a*B;
            int u=a+b;
            b=-a; a=u;
        }
    }
    std::fill(std::begin(ids),std::end(ids),-1);
}

// The stride B exceeds twice the diameter. Subtraction of the minimum key
// translates that first cell to (0,0) without any collisions of axial coordinates.
bool representative(int h){
    int orig[max_h+1], t[max_h+1];
    for(int j=0;j<h;j++) orig[j]=cells[j]-O;
    std::sort(orig,orig+h);
    assert(orig[0]==0);
    for(int k=1;k<12;k++){
        for(int j=0;j<h;j++) t[j]=tx[cells[j]][k];
        std::sort(t,t+h);
        for(int j=1;j<h;j++){
            int diff=t[j]-t[0]-orig[j];
            if(diff<0)return false;
            if(diff>0)break;
        }
    }
    return true;
}

struct Graph {
    int n=0, label[max_v], mate[max_v];
    Mask nb[max_v]={}, left=0, matched=0, force[max_v], forbidden=0;
    Mask seen=0, repeated=0;
    std::vector<Mask> opt;
    int vertex(int k,int parity){
        assert(0<=k && k<VZ);
        if(ids[k]<0){
            assert(n<max_v);
            label[n]=k;
            ids[k]=n;
            if(parity==0)left|=bit(n);
            n++;
        }
        assert(bool(left&bit(ids[k]))==(parity==0));
        return ids[k];
    }
    explicit Graph(int h){
        for(int j=0;j<h;j++){
            int v[6],c=centres[cells[j]];
            for(int k=0;k<6;k++) v[k]=vertex(c+dv[k],k%2);
            for(int k=0;k<6;k++){
                int a=v[k], b=v[(k+1)%6];
                nb[a]|=bit(b);nb[b]|=bit(a);
            }
        }
        for(int v=0;v<n;v++){
            ids[label[v]]=-1;
            mate[v]=-1;
        }
    }
    bool augment(int u,Mask& visited){
        for(Mask m=nb[u];m;m&=m-1){
            int v=first(m);
            if(visited&bit(v))continue;
            visited|=bit(v);
            if(mate[v]<0 || augment(mate[v],visited)){
                mate[v]=u;mate[u]=v;return true;
            }
        }
        return false;
    }
    // In an optimum attaining the matching bound, every unmatched vertex is in
    // and each matching edge has precisely one endpoint in. Selection propagates.
    void search(Mask selected,Mask decided,Mask pending){
        while(pending){
            int u=first(pending);
            pending&=pending-1;
            if(selected&bit(u)) continue;
            if((nb[u]&selected)||(forbidden&bit(u)))return;
            selected|=bit(u);decided|=bit(u);
            if(mate[u]>=0)decided|=bit(mate[u]);
            pending|=force[u]&~selected;
        }
        Mask free=left&~decided;
        if(!free){
            assert(decided==bit(n)-1);
            assert(selected);
            repeated|=seen&selected;
            seen|=selected;
            opt.push_back(selected);
            return;
        }
        int u=first(free);
        assert(mate[u]>=0);
        search(selected,decided,bit(u));
        search(selected,decided,bit(mate[u]));
    }
    void solve(){
        for(Mask l=left;l;l&=l-1){
            Mask visited=0;
            augment(first(l),visited);
        }
        for(int v=0;v<n;v++){
            if(mate[v]>=0){
                assert(mate[mate[v]]==v);
                matched|=bit(v);
            }
            force[v]=0;
            for(Mask m=nb[v];m;m&=m-1){
                int w=first(m);
                if(mate[w]<0)forbidden|=bit(v);
                else force[v]|=bit(mate[w]);
            }
        }
        search(0,0,(bit(n)-1)^matched);
        if(opt.empty())throw std::logic_error("matching bound was not attained");
    }
    bool has_unique_pair() const {
        for(int x=0;x<n;x++){
            Mask once=0,twice=0;
            for(Mask s:opt)if(s&bit(x)){twice|=once&s;once|=s;}
            if(once&~twice)return true;
        }
        return false;
    }
};

void inspect(int h){
    Stats& st=counts[h];st.free_count++;
    Graph g(h);g.solve();
    bool pm=(g.matched==bit(g.n)-1);
    st.perfect+=pm;
    if(emit_small_perfect && pm){
        for(int j=0;j<h;j++)
            std::cerr<<(j?" ":"")<<q(cells[j])<<':'<<r(cells[j]);
        std::cerr<<'\n';
    }
    if(g.opt.size()==1){st.f0++;return;}
    if(g.seen!=g.repeated){st.f1++;return;}
    if(!g.has_unique_pair())throw std::logic_error("forcing number exceeds 2");
    st.f2++;st.perfect_f2+=pm;
    std::cerr<<h<<','<<int(pm)<<','<<g.n<<','<<g.opt.size()<<',';
    int order[max_h];
    std::copy(cells,cells+h,order);std::sort(order,order+h);
    for(int i=0;i<h;i++){
        if(i)std::cerr<<' ';
        std::cerr<<q(order[i])<<':'<<r(order[i]);
    }
    std::cerr<<'\n';
}

// fringe[lo..hi) contains all available cells adjacent to the current set.
// Earlier entries at this depth stay forbidden in descendants of later siblings.
// Children append only new neighbours. Restoring those marks restores the parent.
void grow(int h,int lo,int hi,int chi){
    ++counts[h].fixed;
    if(chi==1){
        ++counts[h].disks;
        if(representative(h))inspect(h);
    }
    if(h==target)return;
    for(int k=lo;k<hi;k++){
        const int v=fringe[k];
        int end=hi, next=chi+1;
        for(int d=0;d<6;d++){
            int w=v+step[d];
            if(chosen[w]){
                --next; // subtract one for a shared side
                if(chosen[v+step[(d+1)%6]])++next; // restore a shared corner
            }
            if(w>O&&!known[w]){
                known[w]=true;
                fringe[end++]=w;
            }
        }
        cells[h]=v;chosen[v]=true;
        grow(h+1,k+1,end,next);
        chosen[v]=false;
        for(int j=hi;j<end;j++)known[fringe[j]]=false;
    }
}

int main(int argc,char** argv){
    emit_small_perfect=argc==2 && std::string(argv[1])=="--small-perfect";
    target=emit_small_perfect?10:(argc==2?std::stoi(argv[1]):max_h);
    if(target<1||target>max_h)return 2;
    init();
    cells[0]=O;chosen[O]=known[O]=true;
    int end=0;
    for(int d: step)if(d>0){fringe[end++]=O+d;known[O+d]=true;}
    if(!emit_small_perfect)std::cerr<<"hexagons,perfect,vertices,maximum_sets,cells\n";
    grow(1,0,end,1);
    std::cout<<"h,fixed_polyhexes,fixed_disks,free_disks,perfect,f0,f1,f2,perfect_f2\n";
    for(int h=1;h<=target;h++){
        const auto& c=counts[h];
        assert(c.free_count==c.f0+c.f1+c.f2);
        std::cout<<h<<','<<c.fixed<<','<<c.disks<<','<<c.free_count<<','
                 <<c.perfect<<','<<c.f0<<','<<c.f1<<','<<c.f2<<','<<c.perfect_f2<<'\n';
    }
}
