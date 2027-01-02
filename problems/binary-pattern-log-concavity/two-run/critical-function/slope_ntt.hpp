// Arithmetic for the two finite-field degree certificates of the Ronova slopes.
// Bit-reversed Fourier data with values in [0,2p). C++17, AVX2, 32-bit unsigned residues.
#pragma once
#include <immintrin.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <vector>
#include <utility>
#include <iostream>
#include <chrono>
#include <fstream>
using namespace std;
namespace slope {
using u=uint32_t;
using w=uint64_t;
using vec=vector<u>;
using v8=__m256i;
constexpr u p=PRIME;
#ifndef LOGN
#define LOGN 18
#endif
constexpr int N=1<<LOGN,M=N/2;
static_assert(p>2 && p<(1u<<26) && p%N==1 && N>=256);
constexpr u mul(u a,u b){return w(a)*b%p;}
constexpr u power(u a,int n){
    u v=1;
    for(;n>0;n>>=1,a=mul(a,a))if(n&1)v=mul(v,a);
    return v;
}
constexpr u inv32(u a){
    u x=1;
    for(int i=0;i<5;++i)x*=2-a*x;
    return x;
}
constexpr u mont=(1ull<<32)%p,unmont=power(mont,p-2);
constexpr u norm=power(N,p-2);
static_assert(u(inv32(p)*p)==1);
inline v8 load(const u* v){return _mm256_loadu_si256((const v8*)v);}
inline void store(u* a,v8 x){_mm256_storeu_si256((v8*)a,x);}
inline v8 all(u x){return _mm256_set1_epi32(int(x));}
inline v8 minus8(v8 a,v8 b){return _mm256_sub_epi32(a,b);}
inline v8 plus8(v8 a,v8 b){return _mm256_add_epi32(a,b);}
inline v8 red(v8 a){return _mm256_min_epu32(a,minus8(a,all(2*p)));}
inline v8 add(v8 a,v8 b){return red(plus8(a,b));}
inline v8 sub0(v8 a,v8 b){return plus8(a,minus8(all(2*p),b));}
inline v8 sub(v8 a,v8 b){return red(sub0(a,b));}
inline v8 times(v8 a,v8 b){return _mm256_mullo_epi32(a,b);}
inline v8 high(v8 a,v8 b){
    v8 e=_mm256_mul_epu32(a,b);
    v8 o=_mm256_mul_epu32(_mm256_srli_epi64(a,32),_mm256_srli_epi64(b,32));
    return _mm256_blend_epi32(_mm256_srli_epi64(e,32),o,0xaa);
}
inline v8 montprod(v8 a,v8 b){
    v8 m=times(times(a,b),all(inv32(p)));
    return plus8(all(p),minus8(high(a,b),high(m,all(p))));
}
constexpr u sh(u b){return (w(b)<<32)/p;}
inline v8 fixedprod(v8 a,v8 b,v8 q){
    return minus8(times(a,b),times(high(a,q),all(p)));
}
struct Factor{
    vec a,b;
    void make(vec t,u w0=1){
        a=move(t);b.resize(a.size());
        for(int i=0;i<(int)a.size();++i)a[i]=mul(a[i],w0),b[i]=sh(a[i]);
    }
    v8 prod(int i,v8 x)const{return fixedprod(x,load(&a[i]),load(&b[i]));}
};
struct FFT{
    Factor tw;
    u t4;
    void make(u r){
        assert(power(r,N/2)==p-1);
        vec t(N);
        for(int i=N/2;i>=1;i/=2){
            u a=power(r,N/(2*i)),h=1;
            for(int j=0;j<i;++j){t[i+j]=h;h=mul(h,a);}
        }
        t4=t[3];
        tw.make(move(t));
    }
    template<bool rev>
    inline void pair(v8 &x,v8 &y,v8 a,v8 b)const{
        v8 u0=x;
        if(rev){
            y=fixedprod(y,a,b);
            x=add(u0,y);y=sub(u0,y);
        }else{
            x=add(u0,y);y=fixedprod(sub0(u0,y),a,b);
        }
    }
    static inline v8 one(v8 x){
        const v8 y=_mm256_shuffle_epi32(x,0xb1);
        return add(y,_mm256_blend_epi32(x,minus8(all(2*p),x),0xaa));
    }
    template<bool rev>
    inline void two(v8 &x,v8 &y)const{
        v8 a=_mm256_unpacklo_epi64(x,y),b=_mm256_unpackhi_epi64(x,y);
        pair<rev>(a,b,_mm256_setr_epi32(1,t4,1,t4,1,t4,1,t4),_mm256_setr_epi32(sh(1),sh(t4),sh(1),sh(t4),sh(1),sh(t4),sh(1),sh(t4)));
        x=_mm256_unpacklo_epi64(a,b);y=_mm256_unpackhi_epi64(a,b);
    }
    template<bool rev>
    inline void four(v8 &x,v8 &y)const{
        v8 a=_mm256_permute2x128_si256(x,y,0x20),b=_mm256_permute2x128_si256(x,y,0x31);
        pair<rev>(a,b,_mm256_broadcastsi128_si256(_mm_loadu_si128((const __m128i*)&tw.a[4])),
                  _mm256_broadcastsi128_si256(_mm_loadu_si128((const __m128i*)&tw.b[4])));
        x=_mm256_permute2x128_si256(a,b,0x20);y=_mm256_permute2x128_si256(a,b,0x31);
    }
    template<bool rev>
    inline void short_fft(u* a,int n)const{
        for(int j=0;j<n;j+=16){
            v8 x=load(a+j),y=load(a+j+8);
            if(rev){
                x=one(x);y=one(y);
                two<true>(x,y);four<true>(x,y);
            }
            pair<rev>(x,y,load(&tw.a[8]),load(&tw.b[8]));
            if(!rev){
                four<false>(x,y);two<false>(x,y);
                x=one(x);y=one(y);
            }
            store(a+j,x);store(a+j+8,y);
        }
    }
    template<bool rev>
    inline void stage(u* a,int d,int n)const{
        for(int j=0;j<n;j+=2*d)for(int i=0;i<d;i+=8){
            v8 x=load(a+j+i),y=load(a+j+i+d);
            pair<rev>(x,y,load(&tw.a[d+i]),load(&tw.b[d+i]));
            store(a+j+i,x);store(a+j+i+d,y);
        }
    }
    template<bool rev>
    void fft(u* a,int n=N)const{
        if(n>=8192){
            if(!rev)stage<false>(a,n/2,n);
            fft<rev>(a,n/2);fft<rev>(a+n/2,n/2);
            if(rev)stage<true>(a,n/2,n);
        }else{
            if(!rev)for(int d=n/2;d>8;d/=2)stage<false>(a,d,n);
            short_fft<rev>(a,n);
            if(rev)for(int d=16;d<n;d*=2)stage<true>(a,d,n);
        }
    }
};
struct Ring{
    FFT fw,bw;
    Factor f,rec;
    int n;
    Ring(u root,vec mod,vec neg_inv):n(int(mod.size())-1){
        assert(0<n&&n<M&&mod[0]&&mod[n]==1&&neg_inv.size()==M);
        fw.make(root);bw.make(power(root,p-2));
        // neg_inv = -1/mod (mod X^M).
        mod.resize(N);neg_inv.resize(N);fw.fft<false>(mod.data());fw.fft<false>(neg_inv.data());
        f.make(move(mod),norm);rec.make(move(neg_inv),norm);
    }
    // Fourier image of (ab + qf)/X^M, q = -ab/f mod X^M.
    // The two N^{-1} factors are moved into the multiplier tables.
    void reduce(vec& t,vec& r)const{
        r=t;
        bw.fft<true>(r.data());fill(r.begin()+M,r.end(),0);
        fw.fft<false>(r.data());
        for(int j=0;j<N;j+=8)store(&r[j],rec.prod(j,load(&r[j])));
        bw.fft<true>(r.data());fill(r.begin()+M,r.end(),0);
        fw.fft<false>(r.data());
        for(int j=0;j<M;j+=8)store(&t[j],add(load(&t[j]),f.prod(j,load(&r[j]))));
        for(int j=M;j<N;j+=8)store(&t[j],sub(all(0),add(load(&t[j]),f.prod(j,load(&r[j])))));
    }
    void multiply(vec &a,const vec &b,vec &r)const{
        for(int j=0;j<N;j+=8)store(&a[j],montprod(load(&a[j]),load(&b[j])));
        reduce(a,r);
    }
    vec encode(vec v)const{
        assert(v.size()<=M);
        v.resize(N);
        for(int i=0;i<M;++i)v[i]=mul(v[i],mont);
        fw.fft<false>(v.data());return v;
    }
    vec coeff(vec a,bool normal)const{
        if(normal){
            vec tmp;
            reduce(a,tmp);
        }
        bw.fft<true>(a.data());
        for(auto &v:a)v=mul(v,mul(norm,unmont));
        assert(all_of(a.begin()+M,a.end(),[](u x){return x==0;}));
        if(normal)assert(all_of(a.begin()+n,a.end(),[](u x){return x==0;}));
        a.resize(normal?n:M);return a;
    }
    vec step(vec a,vec& r)const{
        vec t=a;
        for(int i=30-__builtin_clz(p);i>=0;--i){
            multiply(a,a,r);
            if((p>>i)&1)multiply(a,t,r);
        }
        return a;
    }
};
} // namespace slope
