# Finite tests of the two counterexamples in Sections 2 and 3.
from collections import Counter
from itertools import combinations_with_replacement, product
from math import isqrt

if not __debug__:
    raise RuntimeError("Run without -O")


def measure(A):
    h = Counter(x+y for x, y in combinations_with_replacement(A, 2))
    r = Counter(x+y for x, y in product(A, repeat=2))
    j = len(A)
    dp = j*(j+1)//2-len(h)
    dm = j*(j-1)+1-len({x-y for x, y in product(A, repeat=2)})
    return h, r, dp, dm, sum(x*x for x in r.values())


def root():
    for m in range(8, 50):
        A = [0, *range(m, 2*m), 3*m-2, 3*m-1]
        h, r = measure(A)[:2]
        q = sum(h[v] > 1 for v in A)
        T = sum(r[v] for v in A)
        assert q == 2 and T == 4*m+4 and T-3*len(A)+2 == m-3 > q*q
    print('q(0)^2 < T_0 - 3j + 2 for the interval example, 8 <= m <= 49')


def formula(m, k):
    # On [1,m] the ordered multiplicities are 1,...,m,...,1.
    # Adjoining L>3 max(A) adds j off-diagonal sums of weight 2
    # and a double of weight 1, raising energy by 4j+1.
    E = (2*m**3+m)//3 + (2*k*k-k)-(2*m*m-m)
    return (m-1)*(m-2)//2, (m-1)*(m-2), E


def whole_only():
    for m in range(2, 11):
        A = list(range(1, m+1))
        for _ in range(24):
            assert measure(A)[2:] == formula(m, len(A))
            A.append(4*A[-1])
    m, k = 1000, 10000
    dp, dm, E = formula(m, k)
    # V=k^4/E. Lower round each root to disprove even the unrounded W bound.
    Wlo = sum(isqrt(max(0, j**3*E-(3*j-2)*k**4))//(k*k)
              for j in range(2, k+1))
    assert dp < Wlo and dm < 2*Wlo
    print('interval then powers of 4: formula tested at 216 small stages')
    print('exact counts by recurrence for m,k:', m, k)
    print('E delta+ delta- floor-sum lower bound for W, twice that:', E, dp, dm, Wlo, 2*Wlo)
    print('Both inequalities would fail with only the whole-set energy.')


if __name__ == '__main__':
    root()
    whole_only()
