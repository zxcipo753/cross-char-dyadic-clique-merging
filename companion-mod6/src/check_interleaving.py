"""Exact checks of interleaving, equality partitions and the modulo-six bounds."""

from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, isqrt, prod

from check_products import field_rank


def forward(mark, word):
    return all(mark[x][y] for i, x in enumerate(word) for y in word[i+1:])


def equality_pattern(word):
    blocks = {}
    pattern = tuple(blocks.setdefault(x, len(blocks)) for x in word)
    return pattern, tuple(blocks)


def partitions(k):
    patterns = [()]
    for _ in range(k):
        patterns = [p + (b,) for p in patterns for b in range(max(p, default=-1) + 2)]
    return patterns


def feature_rank(mark, degree, prime):
    # Evaluate all products of rows as functions on the three column labels.
    rows = [[prod(mark[i][j] for i in indices) for j in range(3)]
            for indices in product(range(3), repeat=degree)]
    return field_rank(rows, prime)


def check_graphs():
    bells = (1, 1, 2, 5, 15, 52, 203)
    patterns = [partitions(k) for k in range(7)]
    for k, group in enumerate(patterns):
        assert len(set(group)) == len(group) == bells[k] <= k**k

    cases = 0
    pattern_checks = 0
    base_checks = 0
    for mask in range(64):
        off_diagonal = iter((mask >> j) & 1 for j in range(6))
        mark = [[1 if i == j else next(off_diagonal) for j in range(3)] for i in range(3)]
        transpose = [list(row) for row in zip(*mark)]
        cliques = [[word for word in product(range(3), repeat=k) if forward(mark, word)]
                   for k in range(7)]
        strict = [{word for word in words if len(set(word)) == len(word)} for words in cliques]

        # A pattern and a strict first-occurrence word have a unique expansion.
        # With asymmetric edges some expansions fail the forward tests.
        for k in range(1, 7):
            codes = {equality_pattern(word) for word in cliques[k]}
            assert len(codes) == len(cliques[k])
            for pattern in patterns[k]:
                m = 1 + max(pattern)
                actual = {first for p, first in codes if p == pattern}
                assert actual <= strict[m]
                valid = {first for first in strict[m]
                         if forward(mark, tuple(first[b] for b in pattern))}
                assert actual == valid
                pattern_checks += 1
            assert len(cliques[k]) <= sum(len(strict[1+max(p)]) for p in patterns[k])

        for prime in (2, 3):
            incoming = [feature_rank(mark, j, prime) for j in range(4)]
            outgoing = [feature_rank(transpose, j, prime) for j in range(4)]
            width = field_rank(mark, prime)
            for j in range(4):
                # Realize any mark by rows 1-U and standard basis columns in dimension 3.
                R = min(comb(width+j-1, j), comb(3+(prime-1)*j, (prime-1)*j))
                assert max(incoming[j], outgoing[j]) <= R
            for subset in range(8):
                labels = {x for x in range(3) if subset & (1 << x)}
                for j in range(1, 7):
                    count = sum(set(word) <= labels for word in cliques[j])
                    assert count * width**comb(j, 2) >= len(labels)**j
                    base_checks += 1
            for r in (1, 2, 3):
                words = cliques[r]
                matrix = [[prod(mark[x][y] if i <= t else mark[y][x]
                                for t, y in enumerate(b) for i, x in enumerate(a))
                           for b in words] for a in words]
                assert all(matrix[i][i] for i in range(len(words)))
                joined = {tuple(x for pair in zip(a, b) for x in pair)
                          for i, a in enumerate(words) for j, b in enumerate(words)
                          if matrix[i][j]}
                support = sum(map(sum, matrix))
                assert support == len(joined) == len(cliques[2*r]) and joined == set(cliques[2*r])
                rank = field_rank(matrix, prime)
                assert rank <= prod(incoming[t]*outgoing[r-t] for t in range(1, r+1))
                assert len(words)**2 <= rank * support
                cases += 1
    print(f"64 reflexive directed graphs: {cases} field/order cases, {base_checks} base bounds, "
          f"{pattern_checks} equality-partition counts. Bell numbers {bells[1:]}.")


# Numerators of outward base-two logarithms with denominator SCALE. Truncating
# to 12 leading bits before exponentiation keeps every logarithm inexpensive.
SCALE = 1024


@lru_cache(maxsize=4097)
def small_upper(n):
    return (n**SCALE - 1).bit_length()


def log_upper(n):
    shift = max(0, n.bit_length() - 12)
    return SCALE*shift + small_upper(((n-1) >> shift) + 1)


def log_lower(n):
    shift = max(0, n.bit_length() - 12)
    return SCALE*shift + ((n >> shift)**SCALE).bit_length() - 1


def width_six(d):
    return 1 + comb(d+1, 2)


def two_label_bound(d):
    w = width_six(d)
    quartics = w + comb(d+3, 4) - d*d
    # The family size after deleting at most d+1 labels is an integer.
    return d + 1 + isqrt((1 << d) * w * (w + 2*quartics*width_six(d-1)))


def finite_log_caps(d, max_order):
    """Enclose each finite RHS in logarithmic form and divide by its order."""
    w = width_six(d)
    log_w = log_upper(w)
    homogeneous = coordinate = 1
    sum_log_R = log_J = 0
    log_G = [0]
    for k in range(1, max_order+1):
        homogeneous = homogeneous * (w+k-1) // k
        coordinate = coordinate * (d+2*k-1) * (d+2*k) // (2*k*(2*k-1))
        rank_bound = min(homogeneous, coordinate)
        log_R = log_upper(rank_bound)
        log_G.append(2*sum_log_R + log_R)
        sum_log_R += log_R
        log_J += log_upper(k*rank_bound + k-1)

        ell = k
        merge_loss = 0
        while True:
            base_loss = (k*(ell-1)//2) * log_w
            cap = Fraction(d*SCALE + log_J + merge_loss + base_loss, k*SCALE)
            yield cap, k, ell
            if ell % 2:
                break
            ell //= 2
            merge_loss += (k//(2*ell)) * log_G[ell]


def finite_cap(d, max_order):
    best = min(finite_log_caps(d, max_order), key=lambda witness: witness[0])
    if d < 128:
        cap = Fraction(log_upper(two_label_bound(d)), SCALE)
        if cap < best[0]:
            return cap, 2, None
    return best


def check_small_factors():
    # Compare the multiplicative recurrences and the weighted partition upper
    # bound against direct binomial products and explicit partitions.
    for d in range(1, 17):
        w = width_six(d)
        reduced = sum(comb(d, support) for support in range(5)
                      for exps in product((1, 2), repeat=support) if sum(exps) in (0, 2, 4))
        assert reduced == w + comb(d+3, 4) - d*d
        A = [1]
        R = [1]
        J = 1
        certificates = {(k, ell): cap for cap, k, ell in finite_log_caps(d, 6)}
        for k in range(1, 7):
            R.append(min(comb(w+k-1, k), comb(d+2*k, 2*k)))
            A.append(A[-1]*k*R[k])
            J *= k*R[k] + k-1
            assert sum(A[1+max(p)] for p in partitions(k)) <= J
            # Compare the implemented outward logarithm with the whole integer RHS.
            ell = k
            loss = 1
            while True:
                rhs = (1 << d)*J*loss*w**(k*(ell-1)//2)
                scaled_bound = certificates[k, ell]*k*SCALE
                assert scaled_bound.denominator == 1
                assert (rhs**SCALE-1).bit_length() <= scaled_bound.numerator
                if ell % 2:
                    break
                ell //= 2
                loss *= prod(R[t]*R[ell-t] for t in range(1, ell+1))**(k//(2*ell))


def rounded_product_exponent(d, k, ell):
    """Bracket the complete integer RHS using directed 96-bit products."""
    def trim(value, shift, upper):
        cut = max(0, value.bit_length()-96)
        head = ((value-1) >> cut) + 1 if upper else value >> cut
        return head, shift+cut

    def multiply(left, right, upper):
        return trim(left[0]*right[0], left[1]+right[1], upper)

    def power(n, exponent, upper):
        result = (1, 0)
        factor = trim(n, 0, upper)
        while exponent:
            if exponent % 2:
                result = multiply(result, factor, upper)
            factor = multiply(factor, factor, upper)
            exponent //= 2
        return result

    w = width_six(d)
    orders = []
    r = ell
    while r < k:
        orders.append(r)
        r *= 2
    assert r == k
    factors = [(w, k*(ell-1)//2)]
    for j in range(1, k+1):
        R = min(comb(w+j-1, j), comb(d+2*j, 2*j))
        exponent = sum((1 if r == j else 2) * (k//(2*r)) for r in orders if r >= j)
        factors.extend(((j*R + j-1, 1), (R, exponent)))

    bits = []
    for upper in (False, True):
        value = (1, d)
        for n, exponent in factors:
            value = multiply(value, power(n, exponent, upper), upper)
        bits.append(value[0].bit_length()-1 + value[1])
    assert bits[0] == bits[1]
    # Here w is odd and greater than 1, and divides J_k, so the RHS is not a power of 2.
    assert w > 1 and w % 2 == 1
    return bits[0], bits[0]//k + 1


def check_ternary_spaces():
    hyperplanes = 0
    for d in (1, 2, 3):
        points = list(product(range(3), repeat=d))
        mark = [[int(sum(a*b for a, b in zip(x, y)) % 3 == 0) for y in points] for x in points]
        pairs = [[a*b for a, b in zip(mark[i], mark[j])]
                 for i in range(len(points)) for j in range(i+1)]
        assert field_rank(pairs, 3) <= width_six(d) + comb(d+3, 4) - d*d
        for j, column in enumerate(points):
            if any(column):
                rows = [row for row in mark if row[j]]
                assert field_rank(rows, 3) == width_six(d-1)
                hyperplanes += 1
    print(f"Ternary products in dimensions 1, 2, 3 and {hyperplanes} nonzero column tests passed.")


def check_uniform():
    first = 1
    peak = (Fraction(0), 0, 0)
    intervals = 0
    while first < 2**18:
        last = first if first < 128 else min(2**18-1, first + first//64)
        cap, _, _ = finite_cap(last, min(192, isqrt(last)+2))
        ratio = cap*cap / Fraction(first*log_lower(first+1), SCALE)
        peak = max(peak, (ratio, first, last))
        assert ratio < Fraction(723, 100)
        intervals += 1
        first = last+1
    assert intervals == 604 and peak == (Fraction(298840369, 41350144), 11, 11)
    assert Fraction(361, 50) < peak[0] < Fraction(723, 100)
    print(f"{intervals} contiguous certificates for 1 <= d < 2^18: "
          f"maximum {peak[0]} at d={peak[1]}. Analytic tail 361/50.")
    for D, reported in ((16, 2535), (20, 11029), (24, 47269)):
        d = 1 << D
        cap, k, ell = finite_cap(d, 2*isqrt(d//D))
        ceiling = -(-cap.numerator // cap.denominator)
        assert cap*cap < Fraction(723, 100)*d*D
        bits, exact = rounded_product_exponent(d, k, ell)
        assert exact == reported and exact <= ceiling
        print(f"d=2^{D}: k={k}, ell={ell}, log2 K <= {cap}. "
              f"The full integer RHS has floor-log {bits}, giving integer cap {exact}.")


if __name__ == "__main__":
    check_graphs()
    check_small_factors()
    check_ternary_spaces()
    check_uniform()
