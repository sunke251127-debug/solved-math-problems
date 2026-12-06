// Build with g++ -std=c++17 -O3 base_layers.cpp -o base_layers.
// Usage: base_layers m [a1-low a1-high]. Counts all nondecreasing profiles.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <stdexcept>
#include <vector>

using Profile = std::array<unsigned char, 9>;
struct Entry { Profile key{}; unsigned char value = 0; };
constexpr int cache_bits = 21;
constexpr unsigned char impossible = 255;
constexpr int max_sum = 150;
std::vector<Entry> table(1u << cache_bits);
unsigned char need[37][max_sum + 1];
int m, first_low, first_high;
bool replay_witness = true;
uint64_t solved = 0, visited = 0, successful_hits = 0;
std::chrono::steady_clock::time_point start;

size_t slot(const Profile& p) {
    uint64_t x = 0;
    std::memcpy(&x, p.data(), 8);
    x ^= uint64_t(p[8]) * UINT64_C(0x9e3779b97f4a7c15);
    x ^= x >> 29;
    x *= UINT64_C(0xbf58476d1ce4e5b9);
    return x >> (64 - cache_bits);
}

// Return the recipient's original residual sum, or impossible if no child succeeds.
// A nonempty cache entry is used only after comparing the full nine residuals.
// Their sum determines k because it equals k squared.
unsigned char choose(int k, const Profile& p) {
    if (k == 0) return 0;
    Entry& memo = table[slot(p)];
    if (memo.value && memo.key == p) {
        if (memo.value != impossible) ++successful_hits;
        return memo.value;
    }
    ++visited;
    const int w = 2*k-1;
    int total_need = 0;
    for (auto v : p) total_need += need[k][v];
    unsigned char answer = impossible;
    if (total_need <= k) {
        struct Candidate { int score, idx; };
        Candidate candidates[9];
        int count = 0;
        for (int i = 8; i >= 0 && p[i] >= w; --i) {
            if (i < 8 && p[i] == p[i+1]) continue;
            int old = p[i], rest = old-w;
            int delta = (int)need[k-1][rest] - (int)need[k][old];
            if (total_need + delta > k-1) continue;
            int score = (rest == 0 ? -100000 : 0) + 256*delta - old;
            int pos = count++;
            while (pos > 0 && candidates[pos-1].score > score) {
                candidates[pos] = candidates[pos-1];
                --pos;
            }
            candidates[pos] = {score, i};
        }
        for (int j=0; j<count; ++j) {
            int i = candidates[j].idx;
            int old = p[i], rest = old-w;
            Profile child = p;
            while (i > 0 && child[i-1] > rest) {
                child[i] = child[i-1];
                --i;
            }
            child[i] = (unsigned char)rest;
            if (choose(k-1,child) != impossible) {
                answer = (unsigned char)old;
                break;
            }
        }
    }
    memo = {p,answer};
    return answer;
}

void verify_profile(const Profile& target) {
    if (!replay_witness) {
        // By induction on k, a positive cache entry points to a certified child.
        // Each edge assigns exactly the next weight to one residual capacity.
        if (choose(m,target) == impossible) throw std::runtime_error("no partition");
        ++solved;
        return;
    }
    // Follow a concrete witness and credit each odd number to its original bin.
    // This also checks cache hits, independently of the pruning calculation.
    Profile residual = target;
    int sums[9] = {};
    for (int k=m; k>0; --k) {
        Profile p = residual;
        std::sort(p.begin(),p.end());
        unsigned char v = choose(k,p);
        auto pos = std::find(residual.begin(),residual.end(),v);
        if (pos == residual.end() || v < 2*k-1) {
            std::fprintf(stderr,"Unverified target:");
            for (auto t: target) std::fprintf(stderr," %u",unsigned(t));
            std::fprintf(stderr," at k=%d\n",k);
            std::exit(1);
        }
        sums[pos-residual.begin()] += 2*k-1;
        *pos -= 2*k-1;
    }
    if (!std::equal(target.begin(),target.end(),sums))
        throw std::logic_error("incorrect witness");
    ++solved;
}

void profiles(int i, int sum, int low, Profile& target) {
    int high = 2*m+76;
    int lower = std::max(low,sum-(8-i)*high);
    int upper = std::min(high,sum/(9-i));
    if (i == 0) { lower=std::max(lower,first_low); upper=std::min(upper,first_high); }
    for (int v=lower; v<=upper; ++v) {
        target[i] = (unsigned char)v;
        if (i == 8) verify_profile(target);
        else profiles(i+1,sum-v,v,target);
    }
}

void initialize_need(int layer) {
    for (int v=1; v<=max_sum; ++v) need[0][v]=100;
    for (int k=1; k<=layer; ++k) {
        for (int v=0; v<=max_sum; ++v) {
            need[k][v]=need[k-1][v];
            if (v>=2*k-1) need[k][v] = std::min<int>(need[k][v],1+need[k-1][v-(2*k-1)]);
        }
    }
}

#ifndef BASE_LAYERS_NO_MAIN
int main(int argc, char** argv) {
    if (argc>1 && std::strcmp(argv[argc-1],"--dag")==0) {
        --argc; replay_witness=false;
    }
    if (argc != 2 && argc != 4) return 2;
    m=std::atoi(argv[1]);
    if (m<27 || m>36) return 2;
    first_low=argc==4 ? std::atoi(argv[2]) : 78;
    first_high=argc==4 ? std::atoi(argv[3]) : 2*m+76;
    if (first_low<78 || first_high>2*m+76 || first_low>first_high) return 2;
    initialize_need(m);
    start=std::chrono::steady_clock::now();
    Profile target{};
    profiles(0,m*m,78,target);
    double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
    std::printf("m=%d first=%d..%d mode=%s checked=%llu searched=%llu successful_hits=%llu seconds=%.3f\n",
                m,first_low,first_high,replay_witness?"replay":"dag",(unsigned long long)solved,(unsigned long long)visited,
                (unsigned long long)successful_hits,seconds);
}
#endif
