// Integer check of the one-prime and two-prime inequalities for tau_7.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;
using I = int64_t;
using Cell = array<int,3>;
using Grid = vector<Cell>;
using V = array<int,8>;
using Cost = array<I,8>;
using Ray = array<I,33>;
using Masks = vector<V>;
struct Table { int root=0,end=0; I base=0; vector<Ray> f; };
constexpr I unit=1000000000;
constexpr int max_w=25000;
using Registry = map<pair<int,int>,Table>;
Registry read_tables(const char* file) {
    ifstream input(file);
    assert(input);
    Registry out;
    int a,b,n;
    I scale,base;
    while (input>>a>>b>>scale>>base>>n) {
        assert((a==1||a==2) && scale==unit && base>=0 && base<=unit);
        assert(0<n && n<10000);
        Table& t=out[{a,b}];
        assert(!t.root);
        t.root=a;
        t.end=b;
        t.base=base;
        t.f.resize(n);
        I cap=0;
        for (Ray& f:t.f) {
            for (int j=0;j<=(8<<a);++j) {
                assert(input>>f[j]);
                assert(f[j]>=0 && f[j]<=50*unit);
                if (j<=1) assert(f[j]==0);
                if (j>=2) assert(2*f[j-1]<=f[j]+f[j-2]);
            }
            cap+=f[8<<a];
        }
        assert(cap<=50*unit);
    }
    assert(input.eof() && out.size()==7);
    return out;
}

Grid grid(const string& s) {
    assert(s.size()==6);
    Grid g;
    for(int i=0;i<2;++i) for(int j=0;j<4;++j) for(int k=0;k<2;++k) {
        if (i==0 && j==0) continue;
        if (i==s[0]-'0' && k==0) continue;
        if (j==s[1]-'0' && k==s[2]-'0') continue;
        if (i==s[3]-'0' && j==s[4]-'0' && k==s[5]-'0') continue;
        g.push_back({i,j,k});
    }
    return g;
}
const vector<string> names = {"111010","111020","111021","011021"};

bool contains(const Grid& g,const Grid& sub) {
    array<int,4> p={0,1,2,3};
    do {
        for (int t=0;t<8;++t) {
            bool ok=true;
            for (auto c:sub) {
                if (t&4) swap(c[0],c[2]);
                c[0]^=t&1;
                c[1]=p[c[1]];
                c[2]^=(t>>1)&1;
                if (find(g.begin(),g.end(),c)==g.end()) {ok=false;break;}
            }
            if (ok) return true;
        }
    } while(next_permutation(p.begin(),p.end()));
    return false;
}

void check_grids() {
    int count=0;
    for(int m=0;m<8;++m) {
        string s="000000";
        for (int j=0;j<3;++j) s[j]+=m>>j&1;
        for(int i=0;i<2;++i) for(int j=0;j<4;++j) for(int k=0;k<2;++k) {
            s[3]='0'+i;s[4]='0'+j;s[5]='0'+k;
            auto g=grid(s);
            bool good=false;
            for (auto& name:names) good|=contains(g,grid(name));
            assert(good);
            ++count;
        }
    }
    assert(count==128);
}

// Discard a vector only when another is at least as large on each cell.
Masks masks(const Grid& g) {
    const int n=g.size();
    assert(n==7||n==8);
    V init{};
    fill(init.begin(),init.begin()+n,1);
    Masks seen={init};
    for (int s=1;s<8;++s) {
        set<V> add;
        for (Cell c:g) {
            V x{};
            for(int j=0;j<n;++j) {
                bool hit=true;
                for(int r=0;r<3;++r) if((s>>r&1)&&c[r]!=g[j][r]) hit=false;
                x[j]=hit;
            }
            add.insert(x);
        }
        set<V> cand;
        for (V x:seen) for (V a:add) {
            for (int j=0;j<n;++j) a[j]+=x[j];
            cand.insert(a);
        }
        seen.clear();
        for(auto it=cand.rbegin();it!=cand.rend();++it) {
            bool dominated=false;
            for (auto& y:seen) {
                int j=0;
                while(j<n && (*it)[j]<=y[j]) ++j;
                if (j==n) {dominated=true;break;}
            }
            if(!dominated) seen.push_back(*it);
        }
    }
    sort(seen.begin(),seen.end());
    return seen;
}

template<int N> I dot(const V& w,const Cost& g) {
    I s=0;
    for (int i=0;i<N;++i) s+=w[i]*g[i];
    return s;
}
template<int N,bool Pair> struct Test {
    const Masks& q;
    int m;
    const Table& t;
    Cost a{},b{},c{},den{};
    vector<array<I,3>> bounds;
    Test(const Masks& rows,const Table& table,const V& X,const V& Y):
        q(rows),m(int(rows.size())),t(table),bounds(m) {
        assert(t.root==(Pair?2:1));
        for(int i=0;i<N;i++) {
            const int r=11-X[i],s=Pair?13-Y[i]:1;
            assert(3<=r && r<=10 && (Pair?(s>=5 && s<=12):s==1));
            a[i]=Pair?4*((r-1)*(s-1)-1):4*(r-1);
            b[i]=Pair?2*(s-1):2;
            c[i]=Pair?2*(r-1):0;
            den[i]=4*r*s;
        }
    }
    // Signed excess, scaled by four and by unit. Subtracting the
    // right-hand target first avoids any comparison of fractions.
    I excess(const V& w,bool direct=false) {
        I total=(t.base-unit)*dot<N>(w,den);
        Cost x{},y{},z{};
        for(int i=0;i<N;i++) {
            x[i]=a[i]*w[i];
            y[i]=b[i]*w[i];
            z[i]=c[i]*w[i];
        }
        if constexpr(Pair) {
            I top=0;
            for(const V& u:q) {
                I v=0;
                for(int i=0;i<N;i++) v+=I(w[i])*u[i];
                top=max(top,v);
            }
            total+=4*top*(unit-t.base);
        }
        for(const Ray& f:t.f) {
            if(direct) {
                // Slow audit. Maximize independently over B, C and D
                // for each fixed A without using midpoint differences.
                I best=0,last=0;
                for(auto& A:q) {
                    I first=0,r=0,s=0,u=0;
                    for(int i=0;i<N;i++) {
                        first+=x[i]*f[A[i]];
                        if constexpr(Pair) u+=w[i]*f[4*A[i]];
                    }
                    for(auto& B:q) {
                        I rb=0,sb=0;
                        for(int i=0;i<N;i++) {
                            rb+=2*y[i]*f[A[i]+B[i]];
                            if constexpr(Pair) {
                                rb+=w[i]*f[4*B[i]];
                                sb+=2*z[i]*f[A[i]+B[i]]+w[i]*f[4*B[i]];
                            }
                        }
                        r=max(r,rb);
                        s=max(s,sb);
                    }
                    best=max(best,first+u+r+s);
                    last=max(last,u);
                }
                total+=best+last;
                continue;
            }
            // Midpoint bounds on the two pair terms give a separable
            // upper bound. The joint maximum is restored by subtracting
            // the two nonnegative midpoint deficits.
            I best=0,peakB=0,peakC=0,peakD=0;
            for(int k=0;k<m;k++) {
                I p=0,r=0,s=0,u=0;
                for (int i=0;i<N;i++) {
                    int e=q[k][i];
                    p+=x[i]*f[e];
                    r+=y[i]*f[2*e];
                    if constexpr(Pair) {
                        s+=z[i]*f[2*e];
                        u+=w[i]*f[4*e];
                    }
                }
                bounds[k][0]=p+r+s+u;
                bounds[k][1]=r+u;
                bounds[k][2]=s+u;
                peakB=max(peakB,r+u);
                peakC=max(peakC,s+u);
                peakD=max(peakD,u);
                best=max(best,p+2*r+2*s+3*u);  // B=C=A
            }
            auto inner=[&](int k,int axis,const Cost& factors,I peak) {
                I v=bounds[k][axis];
                for(int j=0;j<m && v<peak;j++) {
                    I score=bounds[j][axis];
                    if(score<=v) continue;
                    for(int i=0;i<N;i++) {
                        int e=q[k][i],r=q[j][i];
                        score-=factors[i]*(f[2*e]+f[2*r]-2*f[e+r]);
                    }
                    v=max(v,score);
                }
                return v;
            };
            for(int k=0;k<m;k++) {
                const I s=bounds[k][0];
                if(s+peakB+peakC<=best) continue;
                I u=inner(k,1,y,peakB);
                if(s+u+peakC<=best) continue;
                I v=Pair?inner(k,2,z,peakC):0;
                best=max(best,s+u+v);
            }
            total+=best+peakD;
        }
        return total;
    }
};

string key(V x) {
    string s;
    for (int j:x) if (j) s.push_back(char('0'+j));
    return s;
}
V other(V x) {
    swap(x[0],x[2]);swap(x[1],x[3]);swap(x[5],x[6]);
    return x;
}
template<int N> V standard(V x,V y,V base) {
    constexpr int r[]={0,8415,8866,9387,10000,10732,11628,12754,14229};
    V w{};
    for (int i=0;i<N;i++) {
        I d=5000*(11-x[i]);
        assert(0<=base[i] && base[i]<=25000);
        w[i]=int((I(base[i])*r[y[i]]+d/2)/d);
    }
    return w;
}

struct Witness {
    int end;
    V base;
    map<string,pair<int,V>> changed;
};
map<string,Witness> load_file(string filename,int n) {
    ifstream in(filename);
    assert(in);
    map<string,Witness> cert;
    string x,last;
    while (in>>x) {
        bool detail=x=="-";
        if(detail) assert(in>>x && !last.empty());
        int k;
        V w{};
        assert(in>>k);
        for(int i=0;i<n;i++) assert(in>>w[i]);
        if(detail) {
            assert(cert.at(last).changed.emplace(x,make_pair(k,w)).second);
        } else {
            assert(cert.emplace(x,Witness{k,w,{}}).second);
            last=x;
        }
    }
    assert(in.eof());
    return cert;
}
struct Count {
    int cases=0;
    I minimum=INT64_MAX;
    int audits=0;
};
template<int N,bool Pair>
void verify(const Masks& q,const Table& t,V X,V Y,V w,Count& counts,bool audit) {
    Test<N,Pair> test(q,t,X,Y);
    for(int i=0;i<N;i++) assert(w[i]>=0 && w[i]<=max_w);
    I mass=dot<N>(w,test.den);
    assert(mass>0);
    I excess=test.excess(w);
    if(excess>=0) {
        cerr<<"Nonnegative excess at "<<key(X)<<" "<<key(Y)<<" "<<excess<<"\n";
        exit(1);
    }
    if(audit && (counts.cases==0 || (Pair && counts.audits==1 && t.end>=6))) {
        assert(excess==test.excess(w,true));
        counts.audits++;
    }
    // Floor the normalized margin after the strict check.
    counts.minimum=min(counts.minimum,(-excess)/mass);
    counts.cases++;
}
template<int N> void run(const Registry& data,string path,string name,bool audit) {
    auto q=masks(grid(name));
    bool sym=(name=="111010");
    if(sym) {
        assert((grid(name)==Grid{{0,2,0},{0,2,1},{0,3,0},{0,3,1},{1,0,1},{1,2,1},{1,3,1}}));
        for(auto& x:q) assert(binary_search(q.begin(),q.end(),other(x)));
    }
    auto cert=load_file(path+"/"+name+".txt",N);
    Count single,paired;
    for(const auto& x:q) {
        if(sym && other(x)<x) continue;
        auto& row=cert.at(key(x));
        if(row.end) {
            verify<N,false>(q,data.at({1,row.end}),x,{},row.base,single,audit);
        } else {
            for(const auto& y:q) {
                if(sym && other(x)==x && other(y)<y) continue;
                int end=5;
                V w=standard<N>(x,y,row.base);
                auto it=row.changed.find(key(y));
                if(it!=row.changed.end()) {
                    end=it->second.first;
                    w=it->second.second;
                    row.changed.erase(it);
                }
                verify<N,true>(q,data.at({2,end}),x,y,w,paired,audit);
            }
        }
        assert(row.changed.empty());
        cert.erase(key(x));
    }
    assert(cert.empty());
    cout<<name<<" masks "<<q.size()<<", single "<<single.cases<<", paired "<<paired.cases
        <<", direct audits "<<single.audits+paired.audits<<", minimum margin in billionths "
        <<min(single.minimum,paired.minimum)<<endl;
}
int main(int argc,char** argv) {
    if(argc<3 || argc>4 || (argc==4 && string(argv[3])!="--audit")) {
        cerr<<"Expected PRICE_FILE WEIGHTS_DIRECTORY [--audit]\n";
        return 2;
    }
    auto data=read_tables(argv[1]);
    check_grids();
    for(const auto& s:names) {
        if(grid(s).size()==7) run<7>(data,argv[2],s,argc==4);
        else run<8>(data,argv[2],s,argc==4);
    }
    cout<<"All signed excesses were strictly negative.\n";
}
