// Independent integer replay for the repeated-prime squarefree obstruction.
// g++ -O3 -std=c++17 tools/audit-repeated-prime.cpp -o audit-repeated-prime
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Enable assertions
#endif

using namespace std;
using U = uint64_t;
using I = unsigned __int128;
constexpr int L = 22, P = 1 << L;
constexpr U S = 1'000'000'000'000'000ULL;
using Grid = array<I,L+1>;
using Row = array<int,9>;

I up(I a, U b) {
    return a / b + (a % b != 0);
}

vector<int> primes() {
    // Linear sieve, independently of the primary checker.
    vector<bool> composite(P+1);
    vector<int> ps;
    for (int j=2; j<=P; ++j) {
        if (!composite[j]) ps.push_back(j);
        for (int p : ps) {
            if (j>P/p) break;
            composite[j*p] = true;
            if (j%p==0) break;
        }
    }
    return ps;
}

Grid upper(const vector<int>& ps, int skip, vector<int> starts) {
    vector<pair<int,int>> schedule;
    for (int p : ps) {
        if (p<7 || p==skip) continue;
        int e = upper_bound(starts.begin(),starts.end(),int(schedule.size()))-starts.begin();
        int t = (p>20000) ? (p-1)/3 : 1<<e;
        assert(1<=t && t<p && 2*t<=P);
        schedule.emplace_back(p,t);
    }
    Grid v{};
    for (int j=0; j<=L; ++j) v[j] = up((I(3)*S)<<(3*j),U(P)*P);
    for (auto it=schedule.rbegin(); it!=schedule.rend(); ++it) {
        auto [p,t] = *it;
        const int d = p-t;
        const Grid a = v;
        // For x>=P, V(2x)<=8V(x) by induction. The added linear
        // term preserves this because 2x-t <= 8(x-t).
        for (int j=L; j>=0; --j) {
            const int x = 1<<j;
            assert(a[j] < (I(1)<<121));
            const I hi = j==L ? 8*a[j] : a[j+1];
            assert(hi>=a[j]);
            I diff = hi-a[j];
            if (x>=t) {
                v[j] = a[j] + up(diff + I(x-t)*S,d);
            } else {
                // Use the first branch plus an excess when diff>d.
                I inc = up(diff,p-x);
                if (diff>I(d)*S) {
                    assert(diff < (I(1)<<101));
                    inc += up((diff-I(d)*S)*(t-x),U(d)*(p-x));
                }
                v[j] = a[j]+inc;
            }
        }
    }
    assert(v[0]<v[1] && v[1]<v[2] && v[2]<v[3] && v[3]<20*I(S));
    return v;
}

// At most one full-point mask. All the remaining masks are chosen
// independently, enumerating one digit tuple per nonempty proper support.
Row maxima(int k, int a, int b, int c, int u, int v, int w) {
    const int start[] = {0,2,6,6+k,14+k,14+3*k,14+7*k};
    vector<vector<int>> mask(start[6]);
    int h=0;
    for (int i=0; i<2; ++i) for (int j=0; j<4; ++j) for (int l=0; l<k; ++l) {
        if ((i==0 && j==0) || (i==a && l==0) || (j==b && l==c)
            || (i==u && j==v && l==w)) continue;
        mask[i].push_back(h);
        mask[start[1]+j].push_back(h);
        mask[start[2]+l].push_back(h);
        mask[start[3]+4*i+j].push_back(h);
        mask[start[4]+k*i+l].push_back(h);
        mask[start[5]+k*j+l].push_back(h);
        ++h;
    }
    Row worst{};
    worst[0]=h;
    vector<int> n(h,1);
    auto search = [&](auto&& self,int level)->void {
        if (level==6) {
            Row freq{};
            for (int x:n) ++freq[x];
            int above=0,excess=0;
            for (int j=7; j>=1; --j) {
                // The extra point raises hinge j by one iff some count is at least j.
                above+=freq[j];
                worst[j]=max(worst[j],excess+int(above>0));
                excess+=above;
            }
        } else {
            for (int r=start[level]; r<start[level+1]; ++r) {
                if (mask[r].empty()) continue;
                for (int z:mask[r]) ++n[z];
                self(self,level+1);
                for (int z:mask[r]) --n[z];
            }
        }
    };
    search(search,0);
    return worst;
}

void replay(const Grid& f,int k) {
    // Use chords between powers of two. Scale by 4 to keep full precision.
    array<U,9> y{};
    for (int j=1; j<=4; j*=2) for (int i=j; i<=2*j; ++i) {
        int n = j==1 ? 0 : j==2 ? 1 : 2;
        y[i] = U((4/j)*((2*j-i)*f[n]+(i-j)*f[n+1]));
    }
    assert(y[1]<=y[2]);
    for (int i=2; i<=7; ++i) assert(y[i-1]+y[i+1]>=2*y[i]);
    int cases=0;
    U largest=0;
    // By relabeling digits, the three lines fix (0,0,*), (a,*,0)
    // and (*,b,c) with a,b,c binary. The final point may also use
    // one fresh digit on each axis.
    for (int a=0; a<2; ++a) for (int b=0; b<2; ++b) for (int c=0; c<2; ++c)
    for (int u=0; u<2; ++u) for (int v=0; v<=b+1; ++v) for (int w=0; w<=c+1; ++w) {
        if ((u==0 && v==0) || (u==a && w==0) || (v==b && w==c)) continue;
        Row B = maxima(k,a,b,c,u,v,w);
        int h=B[0], disjoint=h==7*k-7;
        assert(h>=7*k-7);
        assert(B[1]<=7*k+12-disjoint*min(k,4));
        assert(B[2]<=2*k+12-disjoint && B[3]<=k+8-disjoint);
        for (int j=4; j<=7; ++j) assert(B[j]<=8-j);
        I total=I(h)*y[1]+I(B[1])*(y[2]-y[1]);
        for (int j=2; j<=7; ++j) total+=I(B[j])*(y[j-1]+y[j+1]-2*y[j]);
        assert(total<I(4)*h*S);
        largest=max(largest,U(up(total,4*h)));
        ++cases;
    }
    cout<<"Width "<<k<<", normalized layouts "<<cases
        <<", largest upper bound in units of 10^-15: "<<largest<<"\n";
}

int main() {
    auto ps=primes();
    auto f=upper(ps,0,{0,1,5,9,16,29,52,92,161,287,519,953,1770});
    assert(2*f[1]+f[2]<3*I(S));
    replay(f,5);
    replay(upper(ps,11,{0,1,3,7,15,28,50,90,158,284,514,940,1778}),3);
    replay(upper(ps,23,{0,1,4,7,15,28,51,90,159,285,517,946,1791}),4);
    cout<<"All upper bounds passed.\n";
}
