// Check the finite projective chart in the quadratic residue field.
// Input rows are coefficient arrays in u. All modular arithmetic exact.
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
#include <algorithm>
using namespace std;
#ifndef PRIME
#define PRIME 509
#endif
constexpr int p=PRIME;
static_assert(233<=p&&p<=1021);
int d,recip[p];
struct El{
    int a=0,b=0;
    bool zero()const{return a==0&&b==0;}
    El operator+(const El&z)const{return {(a+z.a)%p,(b+z.b)%p};}
    El operator-(const El&z)const{return {(a+p-z.a)%p,(b+p-z.b)%p};}
    El operator*(const El&z)const{return {(a*z.a+d*b*z.b)%p,(a*z.b+b*z.a)%p};}
    El inv()const{
        int k=recip[((a*a)%p+p-d*b*b%p)%p];
        assert(k);
        return {a*k%p,(p-b)*k%p};
    }
};
using Poly=vector<El>;
void trim(Poly&x){while(!x.empty()&&x.back().zero())x.pop_back();}
Poly add(Poly x,const Poly&y,int c=1){
    x.resize(max(x.size(),y.size()));
    for(int i=0;i<(int)y.size();++i)x[i]=x[i]+El{(p+c)%p,0}*y[i];
    trim(x);return x;
}
Poly prod(const Poly&x,const Poly&y){
    if(x.empty()||y.empty())return {};
    Poly r(x.size()+y.size()-1);
    for(int i=0;i<(int)x.size();++i){
        for(int j=0;j<(int)y.size();++j)r[i+j]=r[i+j]+x[i]*y[j];
    }
    trim(r);return r;
}
void reduce_poly(Poly&x,const Poly&y){
    assert(y.size());
    El inv=y.back().inv();
    while(x.size()>=y.size()){
        int s=x.size()-y.size();
        El a=x.back()*inv;
        for(int j=0;j<(int)y.size();++j)x[j+s]=x[j+s]-a*y[j];
        assert(x.back().zero());
        trim(x);
    }
}
Poly euclid(Poly a,Poly b){
    while(b.size()){
        if(b.size()==1)return b;
        reduce_poly(a,b);a.swap(b);
    }
    return a;
}
bool divisible(Poly x,const Poly&y){
    reduce_poly(x,y);return x.empty();
}
int coeff[3][25][232],deriv[3][25][232];
Poly A,R,S;
void setup(){
    cin>>d;
    assert(d>1&&d<p);
    for(int i=1;i<p;++i){
        assert(i*i%p!=d);
        for(int j=1;j<p;++j)if(i*j%p==1)recip[i]=j;
        assert(recip[i]);
    }
    for(int h=0;h<3;++h)for(int g=0;g<25;++g)for(int i=0;i<=227+2*h-2*g;++i){
        int x;cin>>x;assert(cin&&0<=x&&x<p);
        coeff[h][g][i]=x;
        if(i)deriv[h][g][i-1]=x*i%p;
    }
    for(Poly *a:{&A,&R,&S}){
        int n;cin>>n;assert(cin&&1<=n&&n<=116);
        a->resize(n);
        for(auto &x:*a){cin>>x.a;assert(cin&&0<=x.a&&x.a<p);}
        assert(!a->back().zero());
    }
    assert(A.size()==58&&R.size()==116&&S.size()==115);
}
int test(El u){
    int a[232],b[232];
    El t{1,0};
    for(int i=0;i<232;++i){
        a[i]=t.a;b[i]=t.b;t=t*u;
    }
    Poly rows[3],grads[3];
    for(int h=0;h<3;++h){
        for(int g=0;g<25;++g){
            int x=0,y=0,dx=0,dy=0;
            for(int i=0;i<232;++i){
                x+=a[i]*coeff[h][g][i];y+=b[i]*coeff[h][g][i];
                dx+=a[i]*deriv[h][g][i];dy+=b[i]*deriv[h][g][i];
            }
            rows[h].push_back({x%p,y%p});
            grads[h].push_back({dx%p,dy%p});
        }
        trim(rows[h]);trim(grads[h]);
    }
    auto &[X,Y,Z]=rows;
    auto &[D,E,F]=grads;
    Poly H=add(prod(R,prod(Y,Y)),prod(S,prod(X,Z)),-1);
    Poly U=add(prod(R,prod(Y,E)),prod(R,prod(Y,E)));
    U=add(U,prod(S,add(prod(D,Z),prod(X,F))),-1);
    Poly G=euclid(H,U);
    if(G.size()==1)return 0;
    if(G.empty())return -999;
    if(divisible(A,G)&&divisible(Y,G)&&euclid(G,R).size()==1&&
       euclid(G,X).size()==1&&euclid(G,Z).size()==1&&euclid(G,E).size()==1)
       return 1;
    return 1-(int)G.size();
}
int main(){
    setup();
    long long n=0,ex=0,bad=0;
    for(int b=0;b<=(p-1)/2;++b)for(int a=0;a<p;++a){
        int j=test({a,b});
        n+=b?2:1;
        if(j==1)ex+=b?2:1;
        if(j<0){
            if(bad<10)cout<<"bad "<<p<<" "<<a<<" "<<b<<" "<<-j<<endl;
            bad+=b?2:1;
        }
    }
    cout<<"prime "<<p<<" nonsquare "<<d<<" elements "<<n<<" removable "<<ex
        <<" unresolved "<<bad<<endl;
    if(n!=p*p||bad)return 1;
    cout<<"PASS all quadratic length residues"<<endl;
}
