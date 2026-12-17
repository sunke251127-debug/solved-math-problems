// All endpoints are multiples of 2^-42, with checked signed 128-bit intermediates.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <type_traits>
#include <nodes.h>
using namespace std;

#define check(cond) do { if (!(cond)) { \
    cerr << "Enclosure failed at line " << __LINE__ << ": " << #cond << "\n"; exit(1); \
} } while (false)

using Z = int64_t;
using Wide = __int128;
constexpr Z B = Z(1) << 42;
constexpr Wide BB = Wide(B)*B;
Z small(Wide a) {
    check(a > -(Wide(1)<<63) && a < (Wide(1)<<63));
    return Z(a);
}
Z floorScaled(Wide a) {
    return small(a >= 0 ? a>>42 : -((B-1-a)>>42));
}

struct I {
    Z l, h;
    I(Z a = 0) : l(small(Wide(a)*B)), h(l) {}
    I(Z a, Z b) : l(a), h(b) { check(l <= h); }
};
I point(Z v) { return I(v,v); }
I mid(I a) { return point(small((Wide(a.l)+a.h)/2)); }
I operator-(I a) { return I(-a.h,-a.l); }
I operator+(I a, I b) { return I(small(Wide(a.l)+b.l),small(Wide(a.h)+b.h)); }
I operator-(I a, I b) { return a+(-b); }
I operator*(I a, I b) {
    Wide p = Wide(a.l)*b.l, q = Wide(a.l)*b.h, r = Wide(a.h)*b.l, s = Wide(a.h)*b.h;
    return I(floorScaled(min(min(p,q),min(r,s))),-floorScaled(-max(max(p,q),max(r,s))));
}
I inv(I a) {
    check(a.l > 0);
    return I(small(BB/a.h),small((BB+a.l-1)/a.l));
}
I operator/(I a, I b) { return a*inv(b); }
I sq(I a) {
    if (a.h < 0) a = -a;
    Wide l = Wide(a.l)*a.l, r = Wide(a.h)*a.h;
    return I(a.l > 0 ? floorScaled(l) : 0,-floorScaled(-max(l,r)));
}
I sym(Z v) { return I(-v,v); }
I unit(I a) { return I(max(a.l, -B),min(a.h,B)); }
I val(I a) { return a; }
I meet(I x, I y) { return I(max(x.l,y.l),min(x.h,y.h)); }

struct D {
    I v, d;
    D(Z x = 0) : v(x) {}
    D(I a, I b = 0) : v(a), d(b) {}
};

D operator-(D a) { return D(-a.v,-a.d); }
D operator+(D a, D b) { return D(a.v+b.v,a.d+b.d); }
D operator-(D a, D b) { return a+(-b); }
D operator*(D a, D b) { return D(a.v*b.v,a.d*b.v+a.v*b.d); }
D inv(D a) { I q = inv(a.v); return D(q,-a.d*sq(q)); }
D operator/(D a, D b) { return a*inv(b); }
D sq(D a) { return D(sq(a.v),2*a.v*a.d); }
I val(D a) { return a.v; }

template<class T> struct Pair { T a, b; }; // a + i w b
template<class T>
Pair<T> mul(Pair<T> a, Pair<T> b, I z) {
    return {a.a*b.a-z*a.b*b.b, a.a*b.b+a.b*b.a};
}
template<class T>
Pair<T> scale(Pair<T> a, T t) { return {a.a*t, a.b*t}; }
template<class T>
Pair<T> recip(T b, I z) {
    T t = inv(1+z*sq(b));
    return {t,-b*t};
}

I expReal(I g) {
    check(g.l >= -128*B && g.h <= B/100);
    I s = g/512, a(1);
    for (int j = 12; j; --j) a = 1+s*a/j;
    a = a+sym(1);
    for (int j = 0; j < 9; ++j) a = sq(a);
    return a;
}
void trig(I v, I &c, I &s) {
    check(v.l >= 0);
    if (v.h > 12*B) { c = s = sym(B); return; }
    I r = v-mid(v);
    Z width = max(-r.l,r.h);
    v = mid(v);
    I cc(1), ss(1);
    // Taylor polynomials in v. A common absolute remainder is 12^13/26!.
    for (int j = 24; j; j -= 2) {
        cc = 1-v*cc/((j-1)*j);
        ss = 1-v*ss/((j+1)*j);
    }
    c = unit(cc+sym(2)+sym(width)/2);
    s = unit(ss+sym(2)+sym(width)/6);
}
Pair<I> phase(I g, I h, I z) {
    I e = expReal(g), c, s;
    trig(z*sq(h),c,s);
    return {e*c,e*s*h};
}
Pair<D> phase(D g, D h, I z) {
    Pair<I> a = phase(g.v,h.v,z), b = mul(a,{g.d,h.d},z);
    return {D(a.a,b.a),D(a.b,b.b)};
}

// Positive series for two elementary integrals after u = 1-v^2.
I addtail(I, I r, I p, I s, int) {
    return s+I(0,(p*r/(1-r)).h);
}
D addtail(D arg, I r, I p, D s, int n) {
    I slope = n*p/sq(1-r);
    return D(s.v+I(0,(p*r/(1-r)).h),s.d+arg.d*I(0,slope.h));
}

template<class T>
Pair<T> series(T t, T b) {
    T a = t/(1+t), q = b/(1+b);
    I r = point(max(val(a).h,val(q).h));
    check(r.h < 3*B/4);
    T power(1), coef(1), J(1), H = T(1)/3;
    I hcoef = I(1)/3, bound(1);
    int n = 1;
    while (bound.h > B/1000000000) {
        power = power*a;
        coef = power+q*coef;
        hcoef = hcoef*(2*n)/(2*n+3);
        H = H+hcoef*coef;
        J = J+coef/(n+1);
        bound = bound*r;
        ++n;
    }
    H = addtail(q,r,bound,H,n);
    J = addtail(q,r,bound,J,n);
    T t0 = inv((1+t)*(1+b));
    return {t0*J,t0*H};
}

Pair<I> integrals(I t,I b) {
    I c = mid(t), d = mid(b);
    auto u = series(c,d);
    I variation = I(-B,0)*(t-c)+I(-B,0)*(b-d);
    return {u.a+variation/2, u.b+variation/5};
}
Pair<D> integrals(D t,D b) { return series(t,b); }

template<class T>
T weighted(const array<T,3>& w,const array<T,3>& f) {
    T t = w[0]*f[0]+w[1]*f[1]+w[2]*f[2];
    if constexpr (is_same<T,I>::value) {
        auto m = mid(f[2]);
        t = meet(t,m+w[0]*(f[0]-m)+w[1]*(f[1]-m)+w[2]*(f[2]-m));
    }
    return t;
}
template<class T>
struct Params {
    T E, sig;
    array<T,3> weights, d;
    Params(T x, bool left) {
        T u(I(11514235250173,11514235250174)), v = inv(u);
        T r = 1-x, co = 5*(1+x);
        T P = (1+v*sq(x))/(co*(x+v));
        T Q = (u*x+v)/co;
        T C = (2+(u-v)*x-2*sq(x))/co;
        T F = (P+Q)*r+C;
        if constexpr (is_same<T,I>::value) check(!left);
        sig = left ? T(1) : r;
        E = left ? T(1) : r*F;
        if (left) weights = {P,Q,C/r};
        else weights = {r*P/F,r*Q/F,C/F};
        d = {sig*(x-v)/(x+v),sig*(x-u)/(x+u),
             left ? -(1+x)/r : -(1+x)};
    }
};

template<class T>
using Moments = array<T,4>;

template<class T>
Moments<T> density(I y, const Params<T> &p, I z) {
    I h = y/2, r = z*sq(h);
    T s = sq(p.sig), t = s*r;
    array<T,3> re, im;
    for (int i = 0; i < 3; ++i) {
        auto u = integrals(t,sq(p.d[i])*r);
        re[i] = u.a;
        im[i] = p.d[i]*u.b;
    }
    T j = weighted(p.weights,re), l = weighted(p.weights,im);
    auto K = phase(-sq(y)/2*j, sq(y)*h*l,z);
    T a = p.d[0], b = p.d[1], c = p.d[2], t0 = inv(1+t);
    Pair<T> U{1,h*a}, V{1,h*b}, W{1,h*c};
    auto ui = recip(U.b,z), wi = recip(W.b,z);
    auto P = mul(mul(V,W,z),mul(ui,ui,z),z);
    auto f = scale(mul(K,P,z),t0);
    Pair<T> numerator{3*c-a-r*(sq(c)*c+s*a), h*(3*sq(c)+s)};
    auto d = scale(mul(numerator,ui,z),h*t0);
    auto one = mul(f,d,z);
    auto pre = mul(mul(K,V,z),mul(ui,mul(d,d,z),z),z);
    auto two = mul(pre,mul(wi,wi,z),z);
    return {f.a,-one.b,-two.a,mul(two,d,z).b};
}

template<class T>
T compare(const Moments<T> &a, T E, I z) {
    T den = inv(a[0]), u = a[1]*den, v = a[2]*den, h = a[3]*den;
    T r = z*u;
    return -E*v+E*z*sq(u)-(1+2*E*z)*h+(1+E*z)*u*((3+3*r+sq(r))*v-(2+r)*z*sq(u));
}
I dyad(Z m) { check(0 < m && m < (Z(1)<<52)); return I(m/1024,m/1024+1); }
template<class T>
Moments<T> quad(const Params<T> &p,I z) {
    Moments<T> a{};
    for (int j = 0; j < 14; ++j) {
        for (const auto &node : nodes) {
            auto r = density(j+dyad(node[0]),p,z);
            for (int i = 0; i < 4; ++i) a[i] = a[i]+dyad(node[1])*r[i];
        }
    }
    return a;
}

template<class T>
void crossCheck(Z k, I x, Z reference) {
    constexpr bool left = is_same<T,D>::value;
    Params<T> p(T(x),left);
    I z = inv(k*val(p.E));
    auto a = quad(p,z);
    for (T &u : a) u = u+sym(B/1024);
    I phi2(11514235250173,11514235250174);
    I rho = sq(1-x)*(1-x)/(5*x*(phi2-2+(phi2-1)*x));
    I L = val(compare(a,p.E,z));
    meet(L*sq(rho/val(p.E)),I(reference,reference+1));
}
void examplesCheck() {
    for (const auto &a : examples) {
        I x(a[1],a[2]);
        if (x.h <= B/32) crossCheck<D>(a[0],x,a[3]);
        else crossCheck<I>(a[0],x,a[3]);
    }
    cout << "Ten saddle integrals agree with direct counts.\n";
}
template<class T>
int grid(int start, int stop, int pieces, int divs) {
    constexpr bool left = is_same<T,D>::value;
    Z low = 100*B;
    check(B%pieces == 0);
    for (int i = start; i < stop; ++i) {
        I x(i*(B/pieces),(i+1)*(B/pieces));
        T u(x);
        if constexpr (left) u.d = 1;
        Params<T> p(u,left);
        Z mmin = left ? B : max(val(p.E).l,(x/val(p.weights[2])).l);
        check(200*mmin >= 96*B);
        Z zmax = inv(200*point(mmin)).h;
        for (int j = 0; j < divs; ++j) {
            I z(zmax*j/divs,zmax*(j+1)/divs);
            auto r = quad(p,z);
            for (T& a: r) {
                if constexpr (left) a = a + D(sym(B/1024),sym(B/1024));
                else a = a + sym(B/1024);
            }
            auto L = compare(r,p.E,z);
            check(val(r[0]).l > B && val(r[0]).h < 2*B);
            if (left) for (const T& a:r) check(val(a).l >= -16*B && val(a).h <= 16*B);
            if constexpr (left) low = min(low,L.d.l); else low = min(low,L.l);
        }
    }
    cout << (left ? "Derivative" : "Value") << " on [" << start << "/" << pieces << ", " << stop << "/" << pieces << "]: lower endpoint " << low << " / " << B << endl;
    check(low > (left ? B : B/8));
    return (stop-start)*divs;
}
int main() {
    examplesCheck();
    int count = 0;
    count += grid<D>(0,32,1024,16);
    count += grid<I>(32,64,1024,32);
    count += grid<I>(32,64,512,24);
    count += grid<I>(32,64,256,24);
    count += grid<I>(32,64,128,12);
    count += grid<I>(64,96,128,12);
    count += grid<I>(96,112,128,12);
    count += grid<I>(112,128,128,12);
    cout << count << " rectangles certified.\n";
}
