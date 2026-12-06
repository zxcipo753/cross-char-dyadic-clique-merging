"""Check the two examples, the integer-order estimates and the four printed Q counts."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, log2, prod
from pathlib import Path


def check_endpoint_witness():
    rows = [(1, 1, 1, 0, 0), (1, 2, 2, 0, 0), (1, 1, 2, 0, 0),
            (1, 2, 1, 0, 0), (0, 1, 0, 1, 1)]
    gram = [[sum(a*b for a, b in zip(x, y)) for y in rows] for x in rows]
    # These integer checks prove the corresponding residues for every u coprime to 3.
    assert all(gram[i][i] % 3 == 0 for i in range(5))
    assert all(gram[i][j] % 3 for i in range(5) for j in range(5) if i != j)
    assert all(a+b == c+d for a, b, c, d in zip(*rows[:4]))
    a, c = (1, 1, 2, 2), (2, 2, 1, 1)
    assert all((gram[i][j]-a[i]*c[j]) % 3 == 0
               for i in range(4) for j in range(4) if i != j)
    for u in (1, 2, 4, 5, 7, 10):
        assert all((u*u*gram[i][i]) % (3*u) == 0 for i in range(5))
        normalized = [[(u*v*pow(a[i], -1, 3)) % 3 for v in rows[i]] for i in range(4)]
        left, right = [tuple((v+w) % 3 for v, w in zip(*pair))
                       for pair in (normalized[:2], normalized[2:])]
        assert left == (2*u % 3, 0, 0, 0, 0) and right == (u % 3, 0, 0, 0, 0)
    # Nonzero off-diagonals force all endpoint factors to be units.
    for factors in product((1, 2), repeat=5):
        candidates = [{gram[i][j]*pow(factors[i], -1, 3) % 3
                       for i in range(5) if i != j} for j in range(5)]
        assert any(len(column) != 1 for column in candidates)
    print("Four-label normalization and five-label obstruction passed.")


def check_terminal_witness():
    rows = ((2, 0, 0), (2, 3, 0), (0, 0, 2))
    flag = [[(i, j) != (1, 0) for j in range(3)] for i in range(3)]
    assert all(rows[i][i] and flag[i][i] for i in range(3))
    assert all(not flag[i][j] or not rows[i][j] for i in range(3) for j in range(3) if i != j)
    labels = (0, 2, 2, 1, 2, 1, 1, 1)
    signs = [(-1)**i.bit_count() for i in range(8)]
    assert all(flag[x][y] for i, x in enumerate(labels) for y in labels[i:])
    mult = [sum(s for s, x in zip(signs, labels) if x == i) for i in range(3)]
    assert mult == [1, 2, -3]
    assert [sum(a*b for a, b in zip(mult, col)) % 6 for col in zip(*rows)] == [0, 0, 0]
    assert [m*rows[i][i] % 6 for i, m in enumerate(mult)] == [2, 0, 0]
    print("Eight-leaf terminal counterexample over Z/6 passed.")


def check_constants():
    for h in range(1, 13):
        d = 0
        for j in range(1, 16):
            assert d == sum(h**r for r in range(1, j)) <= (h+1)**(j-1)
            assert j*comb(h+j-1, j) == h*comb(h+j-1, j-1) <= h*(h+1)**(j-1)
            assert (h+1)**(2*j) >= (h**j+j*h**(j-1))**2 >= 4*j*h**(2*j-1)
            d = h*(d+1)
    for n in range(1, 33):
        crossing = n*(n+1)
        factor = 4 + Fraction(1, crossing)
        for x in (Fraction(i, 2) for i in range(2*n*n, 2*(n+1)**2+1)):
            best = min(x/j + j for j in range(1, n+3))
            chosen = n if x <= crossing else n+1
            assert best == x/chosen + chosen
            assert best**2/x <= factor <= Fraction(9, 2)
            assert (best**2/x == factor) == (x == crossing)
    for j in range(1, 11):
        t = 2**j
        for e in range(14):
            u = 2**e
            assert 4*t*t + u*(2*u-1) - u*(6*t-1) == 2*(u-t)*(u-2*t) >= 0
    for t in (1, 2, 4, 8, 16):
        assert 2**t <= 2*prod(range(1, 2*t, 2))
    print("Direct and dyadic inequalities and integer-order crossing points passed.")


def check_modulo_six():
    for d in range(1001):
        w = 1 + comb(d+1, 2)
        if d < 3:
            size_bound = 2**d * w
            assert size_bound == (1, 4, 16)[d]
            log_size_squared = log2(size_bound)**2
        else:
            assert w+1 <= 2**d and 2*(w+1) <= (d+1)**2
            L = log2(w+1)
            if d < 16:
                assert L < 8
                log_size_squared = 4.5*d*L
            else:
                assert w+1 <= d**2 and L**2 <= 4*d
                log_size_squared = 4*d*L + L**2
            assert log_size_squared <= 4*d*(L+1)
        assert log_size_squared <= 8*d*log2(d+1)
    print("Modulo-six coefficient eight passed for d = 0 through 1000.")


TABLE = {"sixSlotBase3": (18, 104976, 1889568), "rootedTree": (10, 10040, 101000),
         "tensorSquare": (9, 25797, 601519), "allFive": (20, 185070, 4068090)}


def check_table():
    data = Path(__file__).resolve().parents[1] / "data/table1.txt"
    seen = set()
    for line in data.read_text().splitlines():
        name, count, width, *matrix = line.split()
        k, want4, want5 = TABLE[name]
        assert int(count) == k and len(matrix) == int(width)
        assert all(len(row) == int(width) for row in matrix)
        z = [tuple(int(c) % 3 == 0 for c in row) for row in matrix[:k]]
        delta = Counter(tuple((a-b) % 3 for a, b in zip(z[i], z[j]))
                        for i in range(k) for j in range(k) if int(matrix[j][i]) % 2 == 0)
        # Split a walk at step two. Coordinates are ordinary residues in F_3.
        counts = Counter({(0,)*int(width): 1})
        for length in range(1, 4):
            longer = Counter()
            for x, n in counts.items():
                for y, m in delta.items():
                    longer[tuple((a+b) % 3 for a, b in zip(x, y))] += n*m
            counts = longer
            if length == 2:
                backwards = {tuple(-v % 3 for v in x): n for x, n in counts.items()}
                q4 = sum(n*backwards.get(x, 0) for x, n in counts.items())
        q5 = sum(n*backwards.get(x, 0) for x, n in counts.items())
        assert (q4, q5) == (want4, want5) and name not in seen
        seen.add(name)
        print(f"{name:13} K={k:2}  Q4={q4:,}  Q5={q5:,}")
    assert seen == TABLE.keys()


if __name__ == "__main__":
    check_endpoint_witness()
    check_terminal_witness()
    check_constants()
    check_modulo_six()
    check_table()
