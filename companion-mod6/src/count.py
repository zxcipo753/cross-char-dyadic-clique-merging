"""Bit-sliced ordered convolution and bottom-up clique merging."""
from collections import Counter, defaultdict
from functools import lru_cache
import sys

ZERO = (0, 0)

def run(name, n, table):
    width = len(table)
    assert all(int(v) == 0 if i == j else int(v) in (1,3,4)
               for i,row in enumerate(table) for j,v in enumerate(row))
    rows = [(sum((int(c)%3 == 0)<<j for j,c in enumerate(s)), 0) for s in table[:n]]
    def add(x,y):
        a,b=x
        c,d=y
        return (a & ~(c|d)) | (c & ~(a|b)) | (b&d), (b & ~(c|d)) | (d & ~(a|b)) | (a&c)
    def neg(x):
        return x[1],x[0]
    def conv(a,b):
        out=Counter()
        for x,wx in a.items():
            for y,wy in b.items():
                out[add(x,y)] += wx*wy
        return out
    def power(values,k):
        out={ZERO:1}
        for _ in range(k):
            out=conv(out,values)
        return out
    def square_count(values,pairs):
        return sum(w*w for w in power(values,pairs).values())
    def allowed(i,j):
        return int(table[i][j])%2 == 0
    if name == "allFive":
        assert all(allowed(i,5+i) and allowed(5+i,i) for i in range(5))
        for j in range(10):
            col = [int(table[i][j])%3==0 for i in range(10)]
            assert (sum(col[:5]),sum(col[5:])) == ((1,4) if j<5 else (4,1))
        for j in range(width):
            assert (sum(x[0]>>j&1 for x in rows[:5])-sum(x[0]>>j&1 for x in rows[5:10]))%3==0
        basis={}
        for a,_ in rows:
            while a and a.bit_length() in basis:
                a ^= basis[a.bit_length()]
            if a: basis[a.bit_length()]=a
        assert len(basis)==20
    edges=Counter(add(rows[i],neg(rows[j])) for i in range(n) for j in range(n) if allowed(j,i))
    d2=conv(edges,edges)
    d3=conv(d2,edges)
    raw=Counter(rows)
    for k,z in [(4,d2),(5,d3)]:
        q=sum(v*z.get(neg(x),0) for x,v in d2.items())
        print(name,"moment",k,square_count(raw,k),q)
    adjacency=[sum((allowed(i,j) and allowed(j,i))<<j for j in range(n)) for i in range(n)]
    @lru_cache(None)
    def clique(mask):
        if not mask: return True
        bit=mask & -mask
        rest=mask^bit
        return rest & ~adjacency[bit.bit_length()-1] == 0 and clique(rest)
    for k in ([4,8] if name=="orderEight" else [4]):
        states={1<<i:Counter([w]) for i,w in enumerate(rows)}
        m=1
        while True:
            total=Counter()
            for bins in states.values():
                total.update(bins)
            count=total[ZERO] if m==2*k else square_count(total,k//m)
            print(name,"cliques",k,m,count)
            if m==2*k: break
            next_states=defaultdict(Counter)
            for s,left in states.items():
                for t,right in states.items():
                    if not clique(s|t): continue
                    hist=next_states[s|t]
                    for x,wx in left.items():
                        for y,wy in right.items():
                            hist[add(x,neg(y))] += wx*wy
            states=next_states
            m*=2

for line in sys.stdin:
    tag,n,w,*table=line.split()
    assert int(w)==len(table)
    run(tag,int(n),table)
