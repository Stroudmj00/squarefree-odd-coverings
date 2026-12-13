"""Exact power-of-two grid for the repeated-prime squarefree bounds."""
from math import isqrt

LOG = 22
P = 1 << LOG
S = 10**22
STARTS = {
    0: (0,1,5,9,16,29,52,92,161,287,519,953,1770),
    11:(0,1,3,7,15,28,50,90,158,284,514,940,1778),
    23:(0,1,4,7,15,28,51,90,159,285,517,946,1791),
}


def up(n,d):
    return (n+d-1)//d


def display(n,d=S):
    v=up(n*10**9,d)
    return f"{v//10**9}.{v%10**9:09d}"


def prime_list():
    a=bytearray([1])*(P+1)
    for p in range(2,isqrt(P)+1):
        if a[p]:
            a[p*p::p]=bytes((P-p*p)//p+1)
    return [p for p in range(7,P+1,2) if a[p]]


def diagonal(primes,omit):
    starts=STARTS[omit]
    ps=[p for p in primes if p!=omit]
    X=[1<<j for j in range(LOG+1)]
    v=[up(3*x**3*S,P**2) for x in X]
    # At x>=P the exact diagonal is A*x-B+C*(x/P)^3.
    A,B,C = 0,0,3*P*S
    for i in range(len(ps)-1,-1,-1):
        p=ps[i]
        if p>20000:
            t=(p-1)//3
        else:
            t=1<<sum(j<=i for j in starts)
        assert 1<=t<p
        d=p-t
        # Ascending j ensures v[j+1] is the former suffix value.
        for j in range(LOG):
            x=X[j]
            a=v[j]
            gap=v[j+1]-a
            if x>=t:
                v[j]=a+up(gap+(x-t)*S,d)
            else:
                v[j]=a+max(up(gap,p-x),up(gap,d)-(t-x)*S//(p-x))
        A+=up(A+S,d)
        B+=t*S//d
        C+=up(7*C,d)
        v[LOG]=A*P-B+C
    return v[:4]


def grid(k,disjoint):
    # Total cells and upper hinge sums in the two cases.
    a=int(disjoint)
    rows=[7*k-6-a, 7*k+12-a*min(k,4), 2*k+12-a, k+8-a, 4,3,2,1,0,0]
    w=[rows[0]-rows[1]+rows[2]]
    w.extend(rows[i]-2*rows[i+1]+rows[i+2] for i in range(1,8))
    assert min(w)>=0 and sum(w)==rows[0] and not any(w[4:7])
    return w


def check(v,k):
    a,b,c,d=v
    # 3 lies halfway between 2 and 4.
    V=(a,b,up(b+c,2),c,0,0,0,d)
    for disjoint in (False,True):
        w=grid(k,disjoint)
        total=sum(x*y for x,y in zip(w,V))
        print("width",k,"cells",sum(w),"charge",display(total,S*sum(w)))
        assert total<S*sum(w)


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    assert LOG>=22 and 48<3*LOG
    primes=prime_list()
    for omit in (0,11,23):
        v=diagonal(primes,omit)
        print("Omit",omit,"diagonal",*[display(x) for x in v],flush=True)
        if omit==0:
            assert 2*v[1]+v[2]<3*S
            print("Two by two minus one charge",display(2*v[1]+v[2],3*S))
        check(v,{0:5,11:3,23:4}[omit])
    print("All comparisons are strict.")


if __name__=="__main__":
    main()
