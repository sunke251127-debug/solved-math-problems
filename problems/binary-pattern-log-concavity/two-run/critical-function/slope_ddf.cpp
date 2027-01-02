// Interval products for distinct-degree factorization by baby and giant steps.
// Delivers the degree interval products to the polynomial gcd driver.
// This is only used for the large (117367 and 120893) elimination polynomials.
#include "slope_ntt.hpp"
#include <omp.h>
#include <string>
#include <cstdio>
using namespace slope;
namespace {
using Stamp=chrono::steady_clock;
Stamp::time_point origin;
double elapsed(){return chrono::duration<double>(Stamp::now()-origin).count();}
void put(const vec& z,const string &name){
    ofstream f(name,ios::binary);
    assert(f);f.write((char*)z.data(),z.size()*4);f.close();assert(f);
}
void increment(vec &z,const vec& t){
    for(int i=0;i<N;i+=8)store(&z[i],add(load(&z[i]),load(&t[i])));
}
void difference(vec& z,const vec& a,const vec& b){
    z.resize(N);
    for(int i=0;i<N;i+=8)store(&z[i],sub(load(&a[i]),load(&b[i])));
}
void combine(vector<vec>& q,const Ring& g,const vector<vec>* powers){
    for(int d=1,j=0;d<(int)q.size();d*=2,++j){
#pragma omp parallel for schedule(static)
        for(int c=0;c<(int)q.size()-d;c+=2*d){
            vec tmp;
            if(powers){
                g.multiply(q[c+d],(*powers)[j],tmp);
                increment(q[c],q[c+d]);
            }else g.multiply(q[c],q[c+d],tmp);
        }
    }
}
struct Giant{
    const Ring& g;
    int L,B;
    vector<u> mat;
    vector<vec> powers;
    Giant(const Ring& ring,int l):g(ring),L(l),B((g.n+l-1)/l),mat(size_t(l)*M){
        assert(4<=l&&l<=2048&&(w(p-1)*(p-1)*l)<(1ull<<63));
    }
    void make(const vec& giant,const vec& one){
        // Row i of the matrix represents giant^i in X^M and word Montgomery form.
        // The 8-column panels are contiguous, with the row index varying first.
        vec tmp;
        vec cur=one;
        for(int i=0;i<L;++i){
            auto a=g.coeff(cur,false);
            for(int c=0;c<M;c+=8){
                u *dst=&mat[c*L+i*8];
                for(int j=0;j<8;++j)dst[j]=mul(a[c+j],mont);
            }
            if(i+1==1)cur=giant;
            else g.multiply(cur,giant,tmp);
        }
        for(int j=1;j<B;j*=2){powers.push_back(cur);g.multiply(cur,cur,tmp);}
        cout<<"MATRIX "<<B<<" "<<L<<" "<<elapsed()<<endl;
    }
    vec step(const vec& prev)const{
        vec a=g.coeff(prev,true);
        a.resize(((B+3)/4)*4*L,0);
        vector<vec> z(B,vec(N));
        #pragma omp parallel for schedule(static)
        for(int col=0;col<M;col+=8){
            const u *m=mat.data()+col*L;
            for(int i=0;i<B;i+=4){
                const u *b=a.data()+i*L;
                v8 s0=all(0),s1=all(0),s2=all(0),s3=all(0);
                v8 t0=all(0),t1=all(0),t2=all(0),t3=all(0);
                for(int j=0;j<L;++j){
                    v8 x=load(&m[8*j]),y=_mm256_srli_epi64(x,32);
                    v8 k0=all(b[j]),k1=all(b[j+L]),k2=all(b[j+2*L]),k3=all(b[j+3*L]);
                    s0=_mm256_add_epi64(s0,_mm256_mul_epu32(k0,x)); t0=_mm256_add_epi64(t0,_mm256_mul_epu32(k0,y));
                    s1=_mm256_add_epi64(s1,_mm256_mul_epu32(k1,x)); t1=_mm256_add_epi64(t1,_mm256_mul_epu32(k1,y));
                    s2=_mm256_add_epi64(s2,_mm256_mul_epu32(k2,x)); t2=_mm256_add_epi64(t2,_mm256_mul_epu32(k2,y));
                    s3=_mm256_add_epi64(s3,_mm256_mul_epu32(k3,x)); t3=_mm256_add_epi64(t3,_mm256_mul_epu32(k3,y));
                }
                const v8 even[4]={s0,s1,s2,s3},odd[4]={t0,t1,t2,t3};
                for(int j=0;j<4&&i+j<B;++j){
                    w e[4],o[4];_mm256_storeu_si256((v8*)e,even[j]);_mm256_storeu_si256((v8*)o,odd[j]);
                    for(int k=0;k<4;++k){z[i+j][col+2*k]=e[k]%p;z[i+j][col+2*k+1]=o[k]%p;}
                }
            }
        }
#pragma omp parallel for schedule(static)
        for(int i=0;i<B;++i)g.fw.fft<false>(z[i].data());
        combine(z,g,&powers);
        return move(z[0]);
    }
};
} // namespace
int main(int argc,char**argv){
    assert(argc==6);
    origin=Stamp::now();
    int jobs=stoi(argv[1]),A=stoi(argv[2]),L=stoi(argv[3]),maxblock=stoi(argv[4]),detail=stoi(argv[5]);
    omp_set_num_threads(jobs);
    assert(A>=1&&A<=2048&&jobs>0&&detail>=0);
    ifstream in("ddf-input.bin",ios::binary);
    auto raw=[&](int n){vec a(n);in.read((char*)a.data(),4*n);assert(in);return a;};
    auto header=raw(2);int n=header[0];u r=header[1];
    vec f=raw(n+1),neg=raw(M),one=raw(n),x=raw(n);
    Ring g(r,move(f),move(neg));
    one=g.encode(one);x=g.encode(x);
    vector<vec> baby;
    vec h=x,tmp;
    for(int i=0;i<A;++i){
        baby.push_back(h);h=g.step(move(h),tmp);
        if(i==0||i+1==A||i+1==A/2||i+1==2)put(g.coeff(h,true),"baby"+to_string(i+1)+".bin");
        if((i+1)%64==0||i+1==A)cout<<"BABY "<<i+1<<" "<<elapsed()<<endl;
    }
    Giant giant(g,L);
    if(maxblock>=2)giant.make(h,one);
    for(int j=1;j<=maxblock;++j){
        if(ifstream("finished"))break;
        if(j>1)h=giant.step(h);
        if(j<=3||detail)put(g.coeff(h,true),"giant"+to_string(j)+".bin");
        int chunks=min(A,detail>0?detail:jobs);
        vector<vec> products(chunks);
        #pragma omp parallel for schedule(static)
        for(int b=0;b<chunks;++b){
            int s=A*b/chunks,e=A*(b+1)/chunks;
            vec q,r0;auto &v=products[b];
            difference(v,h,baby[A-1-s]);
            for(int i=s+1;i<e;++i){
                difference(q,h,baby[A-1-i]);
                g.multiply(v,q,r0);
            }
            if(detail)put(g.coeff(v,false),"part"+to_string(j)+"-"+to_string(b)+".bin");
        }
        combine(products,g,nullptr);
        put(g.coeff(products[0],false),"group"+to_string(j)+".bin");
        cout<<"GROUP "<<j<<" "<<elapsed()<<endl;
    }
}
