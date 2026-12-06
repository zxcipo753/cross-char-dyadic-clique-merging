"""Prepare raw mod-six tables. Both counters read the same labelled inputs."""
import itertools
import subprocess
import sys
from pathlib import Path

base = Path(__file__).resolve().parents[2]

def emit(name, n, table):
    print(name, n, len(table), *("".join(map(str, row)) for row in table))

def crt(u, v):
    return (3 * (1 - u) + 4 * (1 - v)) % 6

def inverse(matrix):
    n = len(matrix)
    rows = [sum(x << j for j, x in enumerate(row)) | (1 << (i+n))
            for i,row in enumerate(matrix)]
    for j in range(n):
        i = next(i for i in range(j,n) if rows[i] >> j & 1)
        rows[j],rows[i] = rows[i],rows[j]
        for i in range(n):
            if i != j and rows[i] >> j & 1:
                rows[i] ^= rows[j]
    return [[x >> (j+n) & 1 for j in range(n)] for x in rows]

def tests():
    lines = subprocess.check_output([sys.executable, "-B", str(base/"round5/src/cases.py")], text=True)
    selected = {"exact3","sixSlotBase3","hereditaryDigit","oneClass8"}
    for line in lines.splitlines():
        name,n,w,*rows = line.split()
        if name in selected:
            yield name,int(n),[list(map(int,row)) for row in rows]
        if name == "johnson8_5":
            yield "johnsonSlice",9,[list(map(int,row)) for row in rows]
    triples = list(itertools.combinations(range(6),3))
    def johnson(x,y):
        distance=len(set(x)-set(y))
        return crt(int(distance%2==0),int(distance%3==0))
    yield "johnson6_3",len(triples),[[johnson(x,y) for y in triples] for x in triples]
    root = [[int((i == 0 or i > 5) if j == 0 else
                 (i == j or i == (5 if j < 5 else 0))) for j in range(10)] for i in range(10)]
    yield "rootedTree",10,[[crt(int(i==j or (i,j)==(5,0)),root[i][j])
                            for j in range(10)] for i in range(10)]
    c = [[int((i==j) if i//5==j//5 else (i%5!=j%5)) for j in range(10)] for i in range(10)]
    inv = inverse(root)
    low = [[sum(inv[i][t]*(c[t][j]^(t==j)) for t in range(10))%2 for j in range(10)]
           for i in range(10)]
    v = [c[i]+root[i] for i in range(10)] + [low[i]+[int(i==j) for j in range(10)] for i in range(10)]
    u = [[int(i==j or (i<10 and j<10 and i%5==j%5)) for j in range(20)] for i in range(20)]
    yield "allFive",20,[[crt(u[i][j],v[i][j]) for j in range(20)] for i in range(20)]
    # The support identity is stable under tensor products of both flag tables.
    ub = [[1,1,0],[0,1,1],[1,1,1]]
    vb = [[1,0,1],[1,1,0],[0,0,1]]
    yield "tensorSquare",9,[[crt(ub[i//3][j//3]*ub[i%3][j%3],vb[i//3][j//3]*vb[i%3][j%3])
                             for j in range(9)] for i in range(9)]
    yield "orderEight",4,[[crt(int(i==j or abs(i-j)==1),int(i==j or abs(i-j)==2))
                           for j in range(4)] for i in range(4)]

if __name__ == "__main__":
    for name,n,table in tests():
        emit(name,n,table)
