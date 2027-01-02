// Occupied and empty boundary cells shared by the two independent scans.
// Include after blocks.cpp has supplied SHIFT, dir and the coordinate table.
#pragma once
#include <set>

namespace {
struct Mask {
    int index;
    vector<int> body, positive, negative;
    bool match(int p) const {
        for(int d:positive) if(!cells[p+d]) return false;
        for(int d:negative) if(cells[p+d]) return false;
        return true;
    }
};
vector<Mask> trial[64];
int nextByte(){
    int b=cin.get();
    assert(0<=b&&b<256);
    return b;
}
vector<int> offsets(){
    vector<int> d;
    for(int n=nextByte();n>0;--n){
        int x=nextByte()-32,y=nextByte()-32;
        assert(abs(x)<10 && abs(y)<10);
        d.push_back(x*SHIFT+y);
    }
    return d;
}
void load(){
    int n=nextByte();
    assert(n==60);
    while(n--){
        int id=nextByte();
        assert(id<7);
        Mask z{id, offsets(), offsets(), offsets()};
        assert(z.body.size()==(id==0?2:(id<4?4:6)));
        assert(z.positive.size()*2==z.body.size()*3);
        set<int> yes(z.positive.begin(),z.positive.end());
        set<int> no(z.negative.begin(),z.negative.end());
        assert(yes.count(0));
        for(int t:z.body) {
            assert(yes.count(t));
            for(int d:dir) assert(yes.count(t+d)+no.count(t+d)==1);
        }
        int code=0;
        for(int j=0;j<6;++j) if(yes.count(dir[j])) code|=1<<j;
        trial[code].push_back(z);
    }
}
}
