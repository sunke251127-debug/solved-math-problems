// g++ -O3 -std=c++17 lift_prefix.cpp -o lift_prefix
// lift_prefix m [smallest-largest-part largest-largest-part]
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <vector>

using Mask = uint64_t;
using Count = uint64_t;
constexpr int levels[] = {0,1,3,18,26,36,46,56};
constexpr int floor_part = 78;
int m, cap, first_low, first_high;
int target[9], order[9];
std::vector<Mask> choices[151];
int available[37][151];
Count counts[10][650][72];
Count attempts[10]{}, covered[10]{}, templates[10]{}, direct{};
unsigned random_seed = 27;

unsigned choice_index(unsigned n) {
    random_seed ^= random_seed << 13;
    random_seed ^= random_seed >> 17;
    random_seed ^= random_seed << 5;
    return random_seed % n;
}

// Every subset of planks with the indicated sum appears exactly once.
void enumerate_masks(int first, int sum, Mask mask) {
    if (sum) choices[sum].push_back(mask);
    for (int i=first; i<m && sum+2*i+1<=cap; ++i)
        enumerate_masks(i+1, sum+2*i+1, mask | (Mask(1)<<i));
}

Count num(int h, int sum, int maxpart) {
    int excess = sum-h*floor_part;
    if (excess<0 || excess>h*(maxpart-floor_part)) return 0;
    return counts[h][excess][maxpart-floor_part];
}

bool checked_template(int r, Mask selected[], int budget[]) {
    Mask used=0;
    for (int i=0;i<r;++i) {
        if (used & selected[i]) return false;
        used |= selected[i];
        int total=0;
        for (int j=0;j<m;++j)
            if (selected[i] & (Mask(1)<<j)) total+=2*j+1;
        if (total!=target[i]) return false;
    }
    int minimum=__builtin_ctzll(used), h=9-r;
    int room[9];
    std::copy(budget,budget+h,room);
    for (int i=m-1;i>=minimum;--i) if (!(used & (Mask(1)<<i))) {
        int best=-1, w=2*i+1;
        for (int j=0;j<h;++j)
            if (room[j]>=w && (best<0 || room[j]<room[best])) best=j;
        if (best<0) return false;
        room[best]-=w;
    }
    return true;
}

bool certify(int r, int sum, int maxpart) {
    ++attempts[r];
    int h=9-r, budget[9], total_room=0;
    for (int i=0;i<h;++i) {
        int bound=std::max(floor_part,(sum-i*maxpart+h-i-1)/(h-i));
        budget[i]=bound-levels[h];
        total_room+=budget[i];
    }
    int minimum=0;
    while (minimum*minimum<sum-total_room) ++minimum;
    for (int i=0;i<r;++i) {
        order[i]=i;
        if (!available[minimum][target[i]]) return false;
    }
    std::sort(order,order+r,[&](int x,int y){
        return available[minimum][target[x]]<available[minimum][target[y]];
    });
    const int trials=r<6?20:8;
    for (int t=0;t<trials;++t) {
        Mask used=0, picked[9]{};
        for (int j=0;j<r;++j) {
            int i=order[j], v=target[i], n=available[minimum][v];
            // High lower endpoints leave a longer interval of unused small planks.
            int offset=t?choice_index(std::min(n,2+2*t)):0;
            for (int b=0;b<n;++b) {
                Mask mask=choices[v][(offset+b)%n];
                if (!(used & mask)) {picked[i]=mask;used|=mask;break;}
            }
            if (!picked[i]) break;
            if (j+1==r && checked_template(r,picked,budget)) return true;
        }
    }
    return false;
}

// Fallback verifies each positive result by accounting for every odd plank.
unsigned char need[37][151];
bool assign_single(int k, int bins[]) {
    if (!k) return std::all_of(bins,bins+9,[](int v){return v==0;});
    int total=0;
    for (int i=0;i<9;++i) total+=need[k][bins[i]];
    if (total>k) return false;
    int idx[9], scores[9], n=0, w=2*k-1;
    for (int j=0;j<9;++j) if (bins[j]>=w) {
        bool seen=false;
        for (int i=0;i<n;++i) if (bins[idx[i]]==bins[j]) seen=true;
        if (seen) continue;
        int score=256*(int(need[k-1][bins[j]-w])-need[k][bins[j]])-bins[j];
        if (bins[j]==w) score-=100000;
        int i=n++;
        while (i && scores[i-1]>score) {idx[i]=idx[i-1];scores[i]=scores[i-1];--i;}
        idx[i]=j; scores[i]=score;
    }
    for(int i=0;i<n;++i) {
        int j=idx[i]; bins[j]-=w;
        if(assign_single(k-1,bins)) return true;
        bins[j]+=w;
    }
    return false;
}

void visit(int r,int sum,int maxpart) {
    Count completions=num(9-r,sum,maxpart);
    if (!completions) return;
    if (r>=2 && r<=7 && certify(r,sum,maxpart)) {
        ++templates[r]; covered[r]+=completions; return;
    }
    if (r==8) {
        target[r]=sum;
        int bins[9]; std::copy(target,target+9,bins);
        if (!assign_single(m,bins)) {
            std::fprintf(stderr,"Unsolved:");
            for(int v:target) std::fprintf(stderr," %d",v);
            std::fprintf(stderr,"\n"); std::exit(1);
        }
        ++direct; return;
    }
    int h=9-r;
    int low=(sum+h-1)/h, high=std::min(maxpart,sum-(h-1)*floor_part);
    if (!r) {low=std::max(low,first_low);high=std::min(high,first_high);}
    for (int v=low;v<=high;++v) {
        target[r]=v;visit(r+1,sum-v,v);
        if (!r) {std::printf("largest %d complete\n",v);std::fflush(stdout);}
    }
}

int main(int argc,char**argv) {
    if(argc!=2 && argc!=4) return 2;
    m=std::atoi(argv[1]); if(m<27||m>36)return 2;
    cap=2*m+76;
    first_low=argc==4?std::atoi(argv[2]):floor_part;
    first_high=argc==4?std::atoi(argv[3]):cap;
    for(int h=0;h<=9;++h) for(int s=0;s<=9*(cap-floor_part);++s)
        for(int b=0;b<=cap-floor_part;++b)
            counts[h][s][b]=s==0?1:(!h||!b?0:counts[h][s][b-1]+(s>=b?counts[h-1][s-b][b]:0));
    enumerate_masks(0,0,0);
    for(int v=1;v<=cap;++v) {
        auto &list=choices[v];
        std::sort(list.begin(),list.end(),[](Mask a,Mask b){
            int x=__builtin_ctzll(a), y=__builtin_ctzll(b);
            return x==y?a>b:x>y;
        });
        for(int k=0;k<=m;++k)
            for(Mask mask:list) {if(__builtin_ctzll(mask)<k) break; ++available[k][v];}
    }
    for(int k=0;k<=m;++k) for(int v=1;v<=cap;++v) {
        need[k][v]=100;
        for(int t=1;t<=k;++t) if((v-t)%2==0 && t*t<=v && v<=t*(2*k-t)) {
            need[k][v]=t;break;
        }
    }
    visit(0,m*m,cap);
    Count total=direct;
    for(int r=2;r<=7;++r) {
        std::printf("fixed=%d attempts=%llu templates=%llu covered=%llu\n",r,
            (unsigned long long)attempts[r],(unsigned long long)templates[r],
            (unsigned long long)covered[r]);
        total+=covered[r];
    }
    std::printf("m=%d largest=%d..%d direct=%llu total=%llu\n",m,first_low,first_high,
        (unsigned long long)direct,(unsigned long long)total);
    if(first_low<=floor_part && first_high>=cap && total!=num(9,m*m,cap)) return 1;
}
