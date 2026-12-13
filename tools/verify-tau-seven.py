"""Price construction for the squarefree repeated-seven comparison.

The full check uses unbounded integers and exact fractions. No package
outside the standard library is needed.
"""
from fractions import Fraction as F
from math import isqrt
from bisect import bisect_right

LOG = 20
P = 1 << LOG
S = 10**24
PRICE = 10**9
RANKS = (0,3,7,15,28,50,90,158,280,506,922,1699)

def up(a,b):
    return -((-a)//b)

def stages():
    sieve = bytearray([1])*(P+1)
    for p in range(2,isqrt(P)+1):
        if sieve[p]:
            sieve[p*p::p]=bytes((P-p*p)//p+1)
    out = []
    for p in range(11,P,2):
        if sieve[p]:
            t = 2 << bisect_right(RANKS,len(out))
            if p==17:
                t = 5
            if p>=17500:
                t = (p-1)//3
            assert 1 <= t < p
            out.append((p,t))
    assert out[:8] == [(11,4),(13,4),(17,5),(19,8),(23,8),(29,8),(31,8),(37,16)]
    return out

def mesh(limit):
    return sorted(x<<j for j in range(limit.bit_length()) for x in (1,3,5,7) if x<<j <= limit)

def diagonal(steps):
    """All upper and lower endpoints needed for the chord slopes."""
    points = mesh(2*P-1)
    active = [(j,x,points.index(2*x)) for j,x in enumerate(points) if x<P]
    poly = [(j,x,(4*x//P)**3) for j,x in enumerate(points) if x>=P]
    assert all(4*x%P==0 for _,x,_ in poly)
    lo = [3*x**3*S//(P*P) for x in points]
    hi = [up(3*x**3*S,P*P) for x in points]
    al = au = bl = bu = 0
    cl = cu = 3*P*S
    out = {}
    for i in range(len(steps)-1,2,-1):
        p,t = steps[i]
        d = p-t
        for j,x,k in active:
            y,z = lo[j],hi[j]
            u,v = lo[k]-y,hi[k]-z
            if x>=t:
                lo[j]=y+(u+(x-t)*S)//d
                hi[j]=z+up(v+(x-t)*S,d)
            else:
                lo[j]=y+max(u//(p-x), u//d-up((t-x)*S,p-x))
                hi[j]=z+max(up(v,p-x),up(v,d)-(t-x)*S//(p-x))
        al+=(al+S)//d
        au+=up(au+S,d)
        bl+=t*S//d
        bu+=up(t*S,d)
        cl+=7*cl//d
        cu+=up(7*cu,d)
        for j,x,z in poly:
            lo[j]=al*x-bu+cl*z//64
            hi[j]=au*x-bl+up(cu*z,64)
        if i<=8:
            out[i]={x:(a,b) for x,a,b in zip(points,lo,hi) if x<=8<<i}
            assert all(0<=a<=b and b-a<10**11 for a,b in out[i].values())
    return out

def initial(table):
    pts=sorted(table)
    n=pts[-1]
    rays=[]
    old=F(0)
    for x,y in zip(pts,pts[1:]):
        lower=F(table[y][0]-table[x][1],S*(y-x))
        upper=F(table[y][1]-table[x][0],S*(y-x))
        gamma=upper-old
        assert gamma>=0
        rays.append([F(0)]*x+[gamma]*(n-x))
        old=lower
    return F(table[1][1],S),rays

def prepend(p,t,base,rays):
    """The kth entry of a ray is the price increment from k to k+1."""
    n=len(rays[0])//2
    assert n>t
    slopes=list(map(sum,zip(*rays)))
    gap=[sum(slopes[i:2*i]) for i in range(n+1)]
    assert max(gap[:t+1])<=p-t
    c=[F(1,p-min(i,t)) for i in range(n+1)]
    pure=[F(0)]+[(c[j+1]-c[j])*gap[j+1]+F(int(j>=t),p-t)
                 for j in range(1,n)]
    new=[pure]
    for r in rays:
        new.append([F(0)]+[(1-c[i])*r[i]+c[i]*r[2*i+1] for i in range(1,n)])
        new.append([F(0)]+[c[i]*r[2*i] for i in range(1,n)])
    return base+c[1]*gap[1],new

def prices(steps,diags,root,end):
    base,rays=initial(diags[end])
    for j in range(end-1,root-1,-1):
        base,rays=prepend(*steps[j],base,rays)
    out=[]
    for r in rays:
        assert len(r)==8<<root and r[0]==0
        assert all(x<=y for x,y in zip(r,r[1:]))
        f=[0]
        for x in r:
            f.append(f[-1]+up(PRICE*x.numerator,x.denominator))
        if f[-1]:
            out.append(f)
    return up(PRICE*base.numerator,base.denominator),out

def save(fn):
    steps=stages()
    t=diagonal(steps)
    with open(fn,'w') as fp:
        for root,end in [(1,3),(1,4),(1,5),(1,6),(2,5),(2,6),(2,7)]:
            b,fs=prices(steps,t,root,end)
            print(root,end,PRICE,b,len(fs),file=fp)
            for f in fs:
                print(*f,file=fp)
            print('Price table',root,end,len(fs),'base',b,'last',sum(f[-1] for f in fs),flush=True)


def upper_construction():
    """A 66-class CRT construction with exactly six uses of 7."""
    period=3*5*7*11*13*17
    hit=bytearray(period)
    used=set()
    count=0

    def row(d,restriction):
        nonlocal count
        a=0
        m=d
        for p,r in restriction:
            assert r in range(p)
            a+=m*((r-a)*pow(m,-1,p)%p)
            m*=p
        assert 1<m and period%m==0 and (m==7 or m not in used)
        assert 0<=a<m
        used.add(m)
        hit[a::m]=bytes([1])*(period//m)
        count+=1

    for j in range(1,7):
        row(1,[(7,j)])
    for j,d in enumerate((1,7),1):
        row(d,[(3,j)])
    for j,d in enumerate((1,3,7,21),1):
        row(d,[(5,j)])
    D=[d for d in range(1,106) if 105%d==0]
    assert len(D)==8
    for i,d in enumerate(D):
        for p in (11,13,17):
            row(d,[(p,p-8+i)])
        row(d,[(11,1+i//4),(13,1+i%4)])
        row(d,[(11,0),(17,i)])
        row(d,[(13,0),(17,i+1)])
    gaps=[(0,j,8) for j in range(1,5)]+[(1,0,0),(2,0,0)]
    for d,xyz in zip(D,gaps):
        row(d,zip((11,13,17),xyz))
    assert count==66 and len(used)==61 and all(hit)
    print("Six uses of 7 cover the period",period,"with",count,"classes.",flush=True)


def main():
    import argparse
    from pathlib import Path
    from subprocess import run
    from tempfile import TemporaryDirectory

    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin",type=Path,required=True,help="Compiled tau-seven-masks executable")
    parser.add_argument("--audit",action="store_true",help="Test selected cases again without pruning")
    args=parser.parse_args()
    upper_construction()
    cert=Path(__file__).resolve().parents[1]/"certificates"/"tau-seven"
    with TemporaryDirectory() as tmp:
        table=Path(tmp)/"prices.txt"
        save(table)
        run([str(args.bin.resolve()),str(table),str(cert)]+(["--audit"] if args.audit else []),check=True)


if __name__=="__main__":
    main()
