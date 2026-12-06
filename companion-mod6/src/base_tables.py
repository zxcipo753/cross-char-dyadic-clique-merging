"""Emit raw left/right CRT tables. Consumers independently compute all invariants."""
from pathlib import Path
import itertools
data = Path(__file__).resolve().parents[1] / "data"
def emit(name, live, table):
    n=len(table)
    assert all((r==0 if i==j else r in (1,3,4)) for i,row in enumerate(table) for j,r in enumerate(row))
    print(name,live,n,*(''.join(map(str,row)) for row in table))
base = (data / "packed-vectors.txt").read_text()
for row in base.splitlines():
    name,mode,d,n,*items=row.split()
    if name not in {'exact3','probe4','probe7','wrapB','lift5','tripleClone','tripleTagged'}:continue
    d,n=int(d),int(n); pairs=[[[int(x)//6**j%6 for j in range(d)] for x in s.split(',')] for s in items]
    tab=[[sum(x*y for x,y in zip(u,v))%6 for _,v in pairs] for u,_ in pairs]
    emit(name,n-{'tripleClone':2,'tripleTagged':6}.get(name,0),tab)
patterns=[p for p in itertools.product(range(2),repeat=6) if (sum(p[:3])-sum(p[3:]))%3==0]
n=6+len(patterns)
tab=[[3*int(i!=j) for j in range(n)] for i in range(n)]
for j,p in enumerate(patterns,6):
    for i,v in enumerate(p):tab[i][j]=(tab[i][j]+4*v)%6
tab[0][next(j for j in range(6,n) if tab[0][j]==1)]=4
emit('tenDirections',6,tab)
def slotgroup(i):return i%3 if i<96 else i-93
def digit(i,j):
    if i<96 and j<96:
        h=((i//3)^(j//3)).bit_count()
        a=slotgroup(i)!=slotgroup(j) or h%2==1
        b=h%3!=0
    else:
        a=slotgroup(i)!=slotgroup(j)
        b=(i<96 and i%3==j-95) or (j<96 and j%3==i-95)
    return (3*a+4*b)%6
emit('digitSlots',96,[[digit(i,j) for j in range(98)] for i in range(98)])
# Six-slot saturated lift of a three-point base, counted on its 18 regular rows.
M=3;g=6*M;n=g+22
def satlift(i,j):
    def group(k):return k%6 if k<g else 6+k-g
    a=group(i)!=group(j) or (i<g and j<g and i//6!=j//6)
    if i<g and j<g:b=i//6!=j//6
    elif i<g:b=patterns[j-g][i%6]
    elif j<g:b=patterns[i-g][j%6]
    else:b=0
    return (3*a+4*b)%6
emit('sixSlotBase3',g,[[satlift(i,j) for j in range(n)] for i in range(n)])
