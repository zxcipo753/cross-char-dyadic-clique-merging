"""Raw canonical tables and a designated list of rows. No energy code lives here."""
import itertools
import subprocess
import sys
from pathlib import Path

generator = Path(__file__).with_name("base_tables.py")
old = subprocess.check_output([sys.executable, "-B", str(generator)], text=True)
for line in old.splitlines():
    print(line)

def emit(name, table, live):
    print(name, live, len(table), *("".join(map(str,row)) for row in table))

def witness(base_count, digit=False):
    patterns = [x for x in itertools.product((0,1), repeat=6)
                if (sum(x[:3])-sum(x[3:]))%3 == 0]
    regular = 3*base_count
    # Pick the selector parity for which rank_2(J+U)=rank_2(U)-1.
    # All active rows are independent for either choice.
    num_selectors = 23
    size = regular + num_selectors
    table = []
    for i in range(size):
        row = []
        for j in range(size):
            if i < regular and j < regular:
                x,e = divmod(i,3)
                y,f = divmod(j,3)
                dist = (x^y).bit_count()
                b = int(dist%3 != 0) if digit else int(x != y)
                u = (e==f and (dist%2==0 if digit else x==y))
                ternary = ((b,1-b,1-b),(b,b,0),(b,0,b))[e][f]
            elif i < regular:
                pos = i%3 + (0 if i//3==0 else 3)
                ternary = patterns[(j-regular)%len(patterns)][pos]
                u = False
            else:
                ternary = int(i!=j)
                u = (i==j)
            row.append((3*int(not u)+4*ternary)%6)
        table.append(row)
    emit("oneClass"+str(base_count),table,regular)
for m in (4,8,32):
    witness(m,m==32)

# Complete Johnson layer: distance is |X\Y| < pq, binary and ternary
# distance-digit tests give canonical CRT entries.
sets = list(itertools.combinations(range(8),5))
emit("johnson8_5", [
    [(3*int((len(set(x)-set(y)))%2!=0)+4*int((len(set(x)-set(y)))%3!=0))%6
     for y in sets] for x in sets],len(sets))

# A deterministic hereditary restriction, retaining all test columns.
base = next(line for line in old.splitlines() if line.startswith("digitSlots "))
_,_,n,*rows = base.split()
perm = sorted(range(int(n)),key=lambda j:(j%5,j))
emit("hereditaryDigit", [[int(rows[i][j]) for j in perm] for i in perm],17)
