"""Independent check of the smallest single and paired margins for grid 111020.
Run from the lean/ folder with assertions enabled. Requires NumPy.
No proof imports these results. No original verifier code or tables are used.
"""
from pathlib import Path
import itertools as it
import numpy as np

if not __debug__:
    raise RuntimeError('Assertions must be enabled.')
grid=[(i,j,k) for i,j,k in it.product(range(2),range(4),range(2)) if (i,j)!=(0,0) and (i,k)!=(1,0) and (j,k)!=(1,1) and (i,j,k)!=(0,2,0)]
assert len(grid)==7
masks=[]
for size in range(1,4):
    for axes in it.combinations(range(3),size):
        loc=[tuple(g[i] for i in axes) for g in grid]
        masks.append([tuple(int(z==p) for p in loc) for z in set(loc)])
allrows=sorted({tuple(1+sum(c) for c in zip(*pick)) for pick in it.product(*masks)},key=sum,reverse=True)
q=[]
for r in allrows:
    if not any(all(i<=j for i,j in zip(r,s)) for s in q):
        q.append(r)
assert len(q)==344
X=tuple(map(int,'4455233'))
assert X in q
record,=[line.split() for line in (Path(__file__).resolve().parents[2]/'certificates/tau-seven/111020.txt').read_text().splitlines() if line.startswith('4455233 ')]
assert int(record[1])==3
w=tuple(map(int,record[2:]))
a=tuple(11-x for x in X)
Q=np.array(q,dtype=np.int64)
AB=Q[:,None,:]+Q[None,:,:]
def solve(base,rays):
    assert sum(f[-1] for f in rays)<16*10**9
    den=sum(i*j for i,j in zip(a,w))
    total=den*(base-10**9)
    relaxed=total
    for values in rays:
        f=np.array(values,dtype=np.int64)
        score=(f[Q]*(np.array(a)-1)*w).sum(axis=1)
        joint=score[:,None]+(f[AB]*w).sum(axis=2)
        i,j=np.unravel_index(joint.argmax(),joint.shape)
        m=sum(t*((z-1)*values[x]+values[x+y]) for t,z,x,y in zip(w,a,q[i],q[j]))
        assert m==int(joint[i,j])
        total+=m
        mid=(f[Q*2]*w).sum(axis=1)
        relaxed+=(int((score*2+mid).max())+int(mid.max())+1)//2
    print('full sums, maximal, maxima, cases',len(allrows),len(q),len(rays),len(q)**2*len(rays))
    print('signed excess times four',total*4,'denominator times four',den*4,'margin',(-total)//den,'looser midpoint sign',relaxed)
    return total*4

from fractions import Fraction as Fr
from math import isqrt
from bisect import bisect_right
P=2**20
S=10**29
# Independent sieve and full update with common denominators.
present=bytearray(b'\1')*P
for i in range(2,1+isqrt(P)):
    if present[i]:
        for j in range(i*i,P,i): present[j]=0
primes=[i for i in range(11,P) if present[i]]
assert len(primes)==82021
ranks=(0,3,7,15,28,50,90,158,280,506,922,1699)
def get_t(q,i):
    if q>=17500: return (q-1)//3
    if q==17: return 5
    return 2**(1+bisect_right(ranks,i))
mesh=sorted(set(odd*(2**j) for j in range(21) for odd in (1,3,5,7) if odd*2**j<2*P))
def div(n,d,up):
    return (n+d-1)//d if up else n//d
def vtable(up):
    cuts={}
    vals={x:div(3*x**3*S,P**2,up) for x in mesh}
    a,b,c=0,0,3*P*S
    for i in range(len(primes)-1,2,-1):
        q=primes[i]
        t=get_t(q,i);d=q-t
        assert 1<=t<q
        a,b,c=div((d+1)*a+S,d,up),div(d*b-t*S,d,up),div((d+7)*c,d,up)
        out={}
        for x in mesh:
            if x>=P:
                out[x]=a*x+b+div(c*x**3,P**3,up)
                continue
            u=vals[x]; v=vals[2*x]
            if x>=t: val=div((d-1)*u+v+(x-t)*S,d,up)
            elif v-u<=d*S: val=div((q-x-1)*u+v,q-x,up)
            else: val=div(((d-1)*u+v)*(q-x)-(t-x)*S*d,d*(q-x),up)
            out[x]=val
        vals=out
        if i in (3,5): cuts[i]=vals
    return cuts
lower,upper=vtable(False),vtable(True)

def prices_for(e,schedule):
    lo,hi=lower[e],upper[e]
    limit=8<<e
    ks=[k for k in mesh if k<=limit]
    rays=[]
    old=Fr(0)
    for x,y in zip(ks,ks[1:]):
        assert lo[x]<=hi[x]
        h=Fr(hi[y]-lo[x],S*(y-x))-old
        assert h>=0
        rays.append([h*max(i-x,0) for i in range(limit+1)])
        old=Fr(lo[y]-hi[x],S*(y-x))
    base=Fr(hi[1],S)
    # Directly evaluate all three endpoint differences of the transfer.
    for p,t in schedule:
        m=(len(rays[0])-1)//2
        def cost(x,u,v):
            if x>=t:return u+(v-u+x-t)/(p-t)
            return max(u+(v-u)/(p-x),u+(v-u)/(p-t)-Fr(t-x,p-x))
        def combined(i):return sum(f[i] for f in rays)
        b=base+cost(1,combined(1),combined(2))
        assert combined(2)-combined(1)<=p-t
        pure=[Fr(0),Fr(0)]
        for j in range(1,m):
            u,v=combined(j+1),combined(2*j+2)
            assert j>=t or v-u<=p-t
            pure.append(pure[-1]+cost(j+1,u,v)-cost(j,u,v))
        new=[pure]
        for f in rays:
            a1,b1=[Fr(0),Fr(0)],[Fr(0),Fr(0)]
            for j in range(1,m):
                def C(u,v): return f[u]+(f[u+v]-f[u])/(p-min(t,j))
                a1.append(a1[-1]+C(j+1,j+1)-C(j,j+1))
                b1.append(b1[-1]+C(j,j+1)-C(j,j))
            new.extend([a1,b1])
        rays=new
        base=b
    def money(x): return -((-x.numerator*10**9)//x.denominator)
    prices=[]
    for f in rays:
        g=[0]
        for u,v in zip(f,f[1:]):g.append(g[-1]+money(v-u))
        assert all(0<=g[j]-g[j-1]<=g[j+1]-g[j] for j in range(1,len(g)-1))
        if g[-1]:prices.append(g)
    return money(base),prices

base,prices=prices_for(3,[(17,5),(13,4)])
assert base==869693 and len(prices)==79
assert solve(base,prices)==-51169607400

# Second test. Keep A fixed across both pair terms. Maximize B and C
# independently at that A. The contribution of D is independent of A.
def pair(base,rays):
    x=tuple(map(int,'3375223'))
    y=tuple(map(int,'2824242'))
    assert x in q and y in q
    a,b=11-np.array(x),13-np.array(y)
    record,=[line.split() for line in (Path(__file__).resolve().parents[2]/
        'certificates/tau-seven/111020.txt').read_text().splitlines() if line.startswith('3375223 ')]
    assert record[1]=='0'
    r=(0,8415,8866,9387,10000,10732,11628,12754,14229)
    w=np.array([(int(v)*r[j]+2500*width)//(5000*width)
                for v,j,width in zip(record[2:],y,a)],dtype=np.int64)
    assert 0<int(w.max())<=25000 and int(w.min())>=0
    assert sum(f[-1] for f in rays)<50*10**9
    den=int(4*(w*a*b).sum())
    zmax=int((Q*w).sum(axis=1).max())
    total=(den-4*zmax)*(base-10**9)
    for f in rays:
        f=np.array(f,dtype=np.int64)
        top=(f[4*Q]*w).sum(axis=1)
        first=(f[Q]*w*4*((a-1)*(b-1)-1)).sum(axis=1)+top
        rb=((f[AB]*(4*w*(b-1))).sum(axis=2)+top[None,:]).max(axis=1)
        rc=((f[AB]*(4*w*(a-1))).sum(axis=2)+top[None,:]).max(axis=1)
        total+=int((first+rb+rc).max())+int(top.max())
    print('paired excess times four',total,'mass',den,'margin',(-total)//den)
    return total

base,prices=prices_for(5,[(23,8),(19,8),(17,5)])
assert base==328045 and len(prices)==223
assert pair(base,prices)==-107948393291848
