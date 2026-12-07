"""Finite checks for products of marking tests and cyclic endpoint tests."""
from collections import defaultdict
from fractions import Fraction
from itertools import permutations, product
from math import comb, gcd, prod


def check_binomial_features(p, e):
    modulus = p**e
    s = modulus - 1
    grid = list(product(range(modulus), repeat=3))
    rows = [(1, 0, 0), (0, 1, 0), (s, 1, 2)]
    for order in (1, 2):
        for selected in product(rows, repeat=order):
            values = {v: int(all(sum(a*b for a, b in zip(u, v)) % modulus == 0
                                 for u in selected)) for v in grid}
            # Newton coefficients are successive forward differences at the origin.
            coeff = values
            for axis in range(3):
                old = coeff
                coeff = {}
                for v in grid:
                    n = v[axis]
                    coeff[v] = sum((-1)**(n-t)*comb(n, t)*old[v[:axis]+(t,)+v[axis+1:]]
                                   for t in range(n+1)) % p
            assert all(sum(alpha) <= order*s for alpha, c in coeff.items() if c)
            if selected == tuple(rows[:order]):
                assert max(sum(alpha) for alpha, c in coeff.items() if c) == order*s
            # Reconstruct three columns using the surviving binomial functions.
            for v in (grid[0], (s, 1, 0), grid[-1]):
                value = sum(c*prod(comb(x, a) for x, a in zip(v, alpha))
                            for alpha, c in coeff.items() if c)
                assert value % p == values[v]


def field_rank(matrix, p):
    rows = [row[:] for row in matrix]
    rank = 0
    for col in range(len(rows[0])):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][col] % p), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        inverse = pow(rows[rank][col] % p, -1, p)
        for i in range(rank+1, len(rows)):
            factor = rows[i][col]*inverse % p
            rows[i] = [(x-factor*y) % p for x, y in zip(rows[i], rows[rank])]
        rank += 1
    return rank


def check_cyclic_fibres(p, e, q, repeated_projections=False):
    P = p**e
    n = 5
    labels = range(n)
    units = [a for a in range(1, q) if gcd(a, q) == 1]
    a = [units[i % len(units)] for i in labels]
    c = [1+i % (q-1) for i in labels]
    # Realize the asymmetric CRT table by its rows and the coordinate columns.
    group = [i//2 if repeated_projections else i for i in labels]
    mark = [[int(i == j or (group[i] != group[j] and (i <= j or (i+j) % 2 == 0)))
             for j in labels] for i in labels]
    table = []
    for i in labels:
        row = []
        for j in labels:
            r = 0 if mark[i][j] else 1
            t = 0 if group[i] == group[j] else a[i]*c[j] % q
            row.append(next(x for x in range(P*q) if x % P == r and x % q == t))
        table.append(row)
    assert all((table[i][j] == 0) == (i == j) for i in labels for j in labels)
    normalized = [[pow(a[i], -1, q)*x % q for x in table[i]] for i in labels]
    assert len({tuple(row) for row in normalized}) == len(set(group))
    s = P-1
    width = 1+comb(n+p-2, p-1) if e == 1 else comb(n+s, s)
    assert field_rank(mark, p) <= width
    product_bound = 1
    for k in (1, 2, 3):
        fibres = defaultdict(list)
        for clique in permutations(labels, k):
            if all(mark[i][j] for pos, i in enumerate(clique) for j in clique[pos+1:]):
                total = tuple(sum(normalized[i][j] for i in clique) % q for j in labels)
                fibres[total].append(clique)
        rank_bound = min(comb(width+k-1, k), comb(n+s*k, s*k))
        product_bound *= k*rank_bound
        for total, cliques in fibres.items():
            ends = {z[-1]: z for z in cliques}
            D = [[prod(mark[i][x] for i in ends[y]) for y in ends] for x in ends]
            assert all((k*c[x]-total[x]) % q == c[x] for x in ends)
            assert all(D[i][i] for i in range(len(D)))
            assert all(sum(col) <= k for col in zip(*D))
            rank = field_rank(D, p)
            assert len(ends) <= k*rank and rank <= rank_bound
            assert len(cliques) <= product_bound
        b = sum(width**i for i in range(1, k))
        assert max(n-b, 0)**k <= q**n * width**comb(k, 2)*product_bound


def check_small_uniform_constant():
    def bits_scaled(n):
        return (n**256).bit_length()-1

    ratios = []
    for d in range(3, 256):
        w = 1+comb(d+1, 2)
        v = min(Fraction(256*d, j)+j*(bits_scaled(w+1)+1) for j in range(1, 17))
        ratios.append((v*v/(256*d*bits_scaled(d+1)), d))
    bound, worst = max(ratios)
    assert (bound, worst) == (Fraction(25030009, 3241472), 13)
    print(f"Integer-order rational maximum {bound} at d={worst}.")


def check_finite_gain():
    d, k = 2**16, 51
    w = 1+comb(d+1, 2)
    N = 2**d * w**comb(k, 2)
    for j in range(1, k+1):
        N *= j*min(comb(w+j-1, j), comb(d+2*j, 2*j))
    b = sum(w**i for i in range(1, k))
    exponent = (N.bit_length()+k-1)//k
    log_cap = (b + 2**exponent - 1).bit_length()
    assert log_cap**2 < 7*d*16
    print(f"At d={d}, k={k} the finite modulo-six bound gives log2 K <= {log_cap}.")


if __name__ == '__main__':
    for prime, exponent in ((2, 1), (2, 2), (3, 1), (3, 2), (5, 1)):
        check_binomial_features(prime, exponent)
    for parameters in ((3, 1, 2), (3, 2, 2), (2, 1, 5), (5, 1, 6), (3, 1, 4), (2, 2, 9)):
        for repeated in (False, True):
            check_cyclic_fibres(*parameters, repeated_projections=repeated)
    residues = {x for x in range(30) if x % 5 or x % 3 == 1}
    assert len(residues) == 26 and {x for x in residues if x % 5 == 0} == {10, 25}
    print("Five prime-power degree checks, twelve directed cyclic fixtures (including repeated "
          "projections and nonunit endpoints), and the 26 residues passed.")
    check_small_uniform_constant()
    check_finite_gain()
