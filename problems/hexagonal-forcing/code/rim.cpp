// Enumerate all possible zero-defect neutral cores (up to 13 cells) and
// recover candidate terminals by reading every third turn of the enlarged rim.
// No forcing numbers, matchings or results from regions.py enter this search.
// Prints z;neutral;whole, where axial coordinates are q:r separated by spaces.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <utility>
#include <vector>

namespace {
constexpr int B=64, O=32*B+32, size=B*B;
constexpr int step[6]={1,B,B-1,-1,-B,1-B};
int cell[14], fringe[96], tx[size][12],target;
bool known[size], chosen[size], shell[size];
int q(int a){return a%B-32;}
int r(int a){return a/B-32;}
long long count[14],unique[14],tight[14], emitted[14];

void precompute(){
    for(int a=0;a<size;a++){
        int u=q(a),v=r(a);
        for(int d=0;d<6;d++){
            tx[a][2*d]=u+v*B;tx[a][2*d+1]=v+u*B;
            int w=u;u=-v;v=w+v;
        }
    }
}
bool smallest(int n){
    int p[14],v[14];
    std::copy(cell,cell+n,p);
    std::sort(p,p+n);
    assert(p[0]==O);
    for(int i=1;i<12;i++){
        for(int j=0;j<n;j++)v[j]=tx[cell[j]][i];
        std::sort(v,v+n);
        for(int j=1;j<n;j++){
            const int a=v[j]-v[0], b=p[j]-p[0];
            if(a<b)return false;
            if(a>b)break;
        }
    }
    return true;
}
void show(int u){std::cout<<q(u)<<':'<<r(u);}
struct Corner {int v,left,right;};
void inspect(int z){
    ++count[z];
    if(!smallest(z))return;
    ++unique[z];
    int pts[64],n=0;
    for(int i=0;i<z;i++){
        const int a=cell[i];
        for(int d:step)if(!shell[a+d]&&!chosen[a+d]){
            pts[n++]=a+d;shell[a+d]=true;
        }
    }
    // B is a tree. Its record has 2*z+4 slots. Equality excludes a
    // repeated face and excludes every chord of the cycle formed by the shell.
    bool ok=n==2*z+4;
    int e=0;
    if(ok){
        for(int i=0;i<n;i++)for(int d:step)e+=shell[pts[i]+d];
        ok=e==2*n;
    }
    if(ok){
        ++tight[z];
        // From the bottommost shell face, trace the exterior counterclockwise.
        // A convex turn has two distinct exterior neighbours. At a concave turn
        // the exterior face stays the same and the interior face changes.
        int v=*std::min_element(pts,pts+n), start=v, d=4;
        assert(!shell[v+step[d]]&&!chosen[v+step[d]]);
        Corner turns[64];int nt=0,ns=0;
        do{
            assert(++ns<=6*(n+z));
            const int s=v+step[d],u=v+step[(d+1)%6];
            assert(!shell[s]&&!chosen[s]);
            if(shell[u]||chosen[u]){
                v=u;d=(d+5)%6;
            }else{
                assert(nt<64);
                turns[nt++]={v,s,u};d=(d+1)%6;
            }
        }while(v!=start||d!=4);
        if(nt==2*z+10)for(int base=0;base<3;base++){
            bool feasible=true;
            // Strictly necessary conditions. Independent validation of the
            // complete geometry and the matching is done on the Python side.
            for(int t=base;t<nt&&feasible;t+=3){
                auto [x,a,b]=turns[t];
                if(!shell[x])feasible=false;
                for(int h=base;h<t&&feasible;h+=3){
                    auto [y,c,f]=turns[h];
                    if(x==y||a==c||a==f||b==c||b==f)feasible=false;
                    for(int s:step){
                        if(c+s==a||c+s==b||f+s==a||f+s==b||a+s==y||b+s==y||c+s==x||f+s==x)
                            feasible=false;
                    }
                }
            }
            if(!feasible)continue;
            ++emitted[z];std::cout<<z<<';';
            for(int i=0;i<z;i++){if(i)std::cout<<' ';show(cell[i]);}
            std::cout<<';';
            for(int t=base;t<nt;t+=3){
                auto [x,a,b]=turns[t];
                if(t!=base)std::cout<<' ';
                show(x);std::cout<<' ';show(a);std::cout<<' ';show(b);
            }
            std::cout<<'\n';
        }
    }
    for(int i=0;i<n;i++)shell[pts[i]]=false;
}

// Redelmeier growth on the triangular lattice. Earlier choices at a given
// depth stay forbidden throughout the remaining siblings. Adding a cell
// adjacent to at least two current cells cannot lead to an induced tree.
void grow(int n,int lo,int hi){
    if(n%3==1)inspect(n);
    if(n==target)return;
    for(int i=lo;i<hi;i++){
        int x=fringe[i],end=hi,k=0;
        for(int d:step)k+=chosen[x+d];
        if(k!=1)continue;
        for(int d:step){
            int u=x+d;
            if(u>O&&!known[u]){known[u]=true;fringe[end++]=u;}
        }
        cell[n]=x;chosen[x]=true;
        grow(n+1,i+1,end);
        chosen[x]=false;
        for(int j=hi;j<end;j++)known[fringe[j]]=false;
    }
}
}
int main(int argc,char**argv){
    target=argc==2?std::atoi(argv[1]):13;
    if(target<1||target>13)return 2;
    std::ios::sync_with_stdio(false);
    precompute();cell[0]=O;chosen[O]=known[O]=true;int end=0;
    for(int d:step)if(d>0){fringe[end++]=O+d;known[O+d]=true;}
    grow(1,0,end);
    std::cerr<<"z,fixed,free,tight_shell,candidates\n";
    for(int z=1;z<=target;z+=3)std::cerr<<z<<','<<count[z]<<','<<unique[z]<<','<<tight[z]<<','<<emitted[z]<<'\n';
}
