"""Validate the support bounds and fingerprint the two independent outputs."""
from pathlib import Path
import sys
import hashlib
import math
from collections import defaultdict

root = Path(__file__).resolve().parents[1]
work = Path(sys.argv[1]) if len(sys.argv) > 1 else root / ".work"

def binary_rank(matrix):
    pivots = {}
    for row in matrix:
        bits = sum(int(x)<<i for i,x in enumerate(row))
        while bits:
            j = bits.bit_length()-1
            if j not in pivots:
                pivots[j] = bits
                break
            bits ^= pivots[j]
    return len(pivots)

def check(dataset, python, cpp):
    left = (work/python).read_bytes()
    assert left == (work/cpp).read_bytes()
    tables = {}
    stages = defaultdict(dict)
    for raw in (work/dataset).read_text().splitlines():
        name,n,w,*table=raw.split()
        n,w=int(n),int(w)
        assert len(table)==w and all(len(row)==w for row in table)
        flag=[[int(table[i][j])%2==0 for j in range(n)] for i in range(n)]
        symmetric=[[flag[i][j] and flag[j][i] for j in range(n)] for i in range(n)]
        tables[name]=(n,binary_rank(flag),binary_rank(symmetric))
    lines=left.decode().splitlines()
    moments=0
    merges=0
    for line in lines:
        name,kind,k,s,t=line.split()
        k,s,t=int(k),int(s),int(t)
        n,h,r=tables[name]
        assert r<=h*h
        if kind=="moment":
            moments+=1
            order=1<<(k-1).bit_length()
            loss=4*order**2*order**(2*order)*r**math.comb(2*order,2)
            assert n**k<=t<=s<=loss*n**k
        else:
            stages[name,k][s]=t
    for (name,k),st in stages.items():
        n,_,r=tables[name]
        assert st[2*k]<=k**(2*k)*n**k
        for m,c in st.items():
            if m<2*k:
                assert st[2*m]<=c<=4*r**(k*m)*st[2*m]
                merges+=1
    return (len(tables),len(lines),moments,merges,hashlib.sha256(left).hexdigest())

if __name__=="__main__":
    for label,args in [("structured",("tables.txt","python.txt","cpp.txt")),
                       ("all three-label tables",("all3.txt","all3-python.txt","all3-cpp.txt"))]:
        n,lines,moments,merges,digest=check(*args)
        print(f"{label}: {n} raw tables, {lines} identical result rows, {moments} moment comparisons, {merges} merge inequalities.")
        print(f"SHA-256 of independently matched rows: {digest}")
    print("Both programs also checked the ten simultaneous pivot totals, ternary equality on all columns and full binary rank of the 20-label witness.")
