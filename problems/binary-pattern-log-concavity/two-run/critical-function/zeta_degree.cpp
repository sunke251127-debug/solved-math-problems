// Distinct-degree factorization of squarefree input. All arithmetic in F_q[x].
// Compile without -DNDEBUG. Input: prime q, degree d and d+1 coefficients low first.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>
using namespace std;
using U=uint32_t;
using W=uint64_t;
using Poly=vector<U>;
static U q;
int deg(const Poly& a) { return int(a.size())-1; }
void trim(Poly& a) {while(!a.empty()&&!a.back()) a.pop_back();}
U inv(U x) {
    assert(x>0&&x<q);
    U r=1;
    for(U n=q-2;n;n>>=1) {
        if(n&1)r=(W(r)*x)%q;
        x=(W(x)*x)%q;
    }
    return r;
}
void monic(Poly& a) {
    if(a.empty()||a.back()==1)return;
    U u=inv(a.back());
    for(U& y:a)y=(W(y)*u)%q;
    assert(a.back()==1);
}
// b is monic. At most 1600 products of residues are added to any entry.
Poly rem(vector<W> a,const Poly& b,Poly* quotient=nullptr) {
    int d=deg(b);
    assert(d>=0&&b.back()==1&&a.size()<=1600);
    if(quotient)quotient->assign(max(0,int(a.size())-d),0);
    for(int i=int(a.size())-1;i>=d;--i) {
        U c=a[i]%q;
        if(quotient)(*quotient)[i-d]=c;
        if(!c)continue;
        W r=q-c;
        for(int j=0;j<d;j++)a[i-d+j]+=r*b[j];
    }
    Poly t(min(d,int(a.size())));
    for(size_t j=0;j<t.size();j++)t[j]=a[j]%q;
    trim(t);
    return t;
}
Poly reduce(const Poly& a,const Poly& b) {
    if(deg(a)<deg(b))return a;
    return rem(vector<W>(a.begin(),a.end()),b);
}
Poly exact(const Poly& a,const Poly& b) {
    Poly c;
    Poly r=rem(vector<W>(a.begin(),a.end()),b,&c);
    assert(r.empty()&&!c.empty()&&c.back()==1);
    return c;
}
Poly gcdp(Poly a,Poly b) {
    while(!b.empty()) {
        monic(b);
        auto c=reduce(a,b);
        a=move(b);b=move(c);
    }
    monic(a);
    return a;
}
Poly mul(const Poly& a,const Poly& b,const Poly& f) {
    if(a.empty()||b.empty())return {};
    assert(deg(a)<deg(f)&&deg(b)<deg(f));
    vector<W> c(a.size()+b.size()-1);
    for(size_t i=0;i<a.size();++i) {
        W x=a[i];
        for(size_t j=0;j<b.size();++j)c[i+j]+=x*b[j];
    }
    return rem(move(c),f);
}
Poly frobenius(Poly a,const Poly& f) {
    Poly s{1};
    for(U n=q;;) {
        if(n&1)s=mul(s,a,f);
        if(!(n>>=1))break;
        a=mul(a,a,f);
    }
    return s;
}
vector<int> degrees(Poly f) {
    monic(f);
    int n=deg(f);
    Poly df(n);
    for(int i=0;i<n;i++)df[i]=(W(i+1)*f[i+1])%q;
    trim(df);
    assert(deg(gcdp(f,df))==0);
    Poly x{0,1},xp=x;
    vector<int> out;
    for(int d=1;2*d<=deg(f);d++) {
        xp=frobenius(move(xp),f);
        auto a=xp;
        if(a.size()<2)a.resize(2);
        a[1]=(a[1]+q-1)%q;trim(a);
        auto g=gcdp(f,move(a));
        assert(deg(g)%d==0);
        if(!deg(g))continue;
        for(int j=0;j<deg(g);j+=d)out.push_back(d);
        f=exact(f,g);
        xp=reduce(xp,f);
    }
    if(deg(f)>0)out.push_back(deg(f));
    return out;
}
int main() {
#ifdef NDEBUG
#error This verifier needs assertions
#endif
    int n;
    while(cin>>q>>n) {
        assert(2<=q&&q<=100000&&1<=n&&n<=800);
        for(U i=2;i*i<=q;i++)assert(q%i);
        Poly f(n+1);
        for(auto &x:f) {cin>>x;assert(cin&&x<q);}
        assert(f.back());
        auto ds=degrees(f);
        cout<<q;
        int total=0;
        for(int i:ds) {cout<<' '<<i;total+=i;}
        assert(n==total);
        cout<<endl;
    }
}
