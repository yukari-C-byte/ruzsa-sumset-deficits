"""Deterministic finite audit, Python 3.9+. Run without -O. No external data."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import lcm

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def tables(moduli, points):
    # Modulus 0 denotes an unrestricted integer coordinate.
    def op(x, y, sign):
        return tuple((a + sign*b) % m if m else a + sign*b
                     for a, b, m in zip(x, y, moduli))
    assert len(set(points)) == len(points) and all(len(p) == len(moduli) for p in points)
    return tuple([[op(x, y, s) for y in points] for x in points] for s in (1, -1))


def check_links(A, x, plus, minus, N, reps, stats):
    others = set(A) - {x}
    back = {plus[x][v]: v for v in A}
    link = {y: {w: back[plus[y][w]] for w in others if plus[y][w] in back}
            for y in others}
    degree = {y: len(link[y]) for y in others}
    unit = lcm(*range(1, len(A)+1))
    weighted = gap = shared = 0
    for w in others:
        dw = degree[w]
        assert dw == len(reps[minus[w][x]]) - 1
        common = N[w] & N[x]
        shared += len(common)
        for y, u in link[w].items():
            dy = degree[y]
            assert link[y][w] == u
            image = set()
            for z, v in link[y].items():
                if z == w:
                    continue
                assert v in common and v not in image
                assert {x, v} != {z, y} and plus[x][v] == plus[z][y]
                assert {w, v} != {z, u} and plus[w][v] == plus[z][u]
                image.add(v)
            assert len(image) == dy - 1
            weighted += (dy-1)*(unit//dw)
            gap += (dw-dy)**2 * (unit//dw)*(unit//dy)
            stats["loops"] += int(w == y)
            stats["u=x"] += int(u == x)
            stats["images"] += len(image)
    rhs = sum(max(d-1, 0) for d in degree.values())
    assert shared == sum(len(N[v])-1 for v in N[x])
    assert shared*unit >= weighted >= rhs*unit
    assert 2*unit*(weighted-rhs*unit) == gap
    stats["roots with gap"] += int(gap > 0)


def layer(j, V, factor, sharpen=False):
    # Minimize the nonnegative integer t by direct comparison.
    a, b = V.numerator, V.denominator
    cost = 2*j if sharpen else 3*j-2
    t = 0
    while t*t*a < factor**2*(j**3*b - cost*a):
        t += 1
    return t


def nonzero_layer(j, D):
    z = (j-1)*(j*(j-1)-2*(D-1))
    t = 0
    while t*t*(D-1) < z:
        t += 1
    return t


def examine(A, plus, minus, stats, inherited=None, symmetric_example=False):
    j = len(A)
    h, r = defaultdict(set), defaultdict(list)
    for x, y in product(A, repeat=2):
        h[plus[x][y]].add((min(x, y), max(x, y)))
        r[minus[x][y]].append((x, y))
    S, D = len(h), len(r)
    dp, dm = j*(j+1)//2-S, j*(j-1)+1-D
    E = sum(len(R)**2 for R in r.values())
    ordered = Counter(plus[x][y] for x, y in product(A, repeat=2))
    assert E == sum(v*v for v in ordered.values())
    N = {x: {y for y in A if len(h[plus[x][y]]) > 1} for x in A}
    zero = minus[A[0]][A[0]]
    Q, P, ab = [], [], 0
    for x in A:
        B = [u for u in A if u != x]
        s = len({plus[u][v] for u in B for v in B})
        H = {minus[u][v] for u in B for v in B}
        d = len(H)
        q = dp - ((j-1)*j//2-s)
        p = dm - ((j-1)*(j-2)+1-d if B else 0)
        assert q == len(N[x])
        mult = [len(r[minus[x][y]]) for y in B]
        a, b = (sum(m >= t for m in mult) for t in (2, 3))
        # A repeated nonzero difference vanishes iff both of its two
        # representations meet x. Each lost value then costs one unit.
        lost = sum(len(R) == 2 and x in R[0] and x in R[1]
                   for t, R in r.items() if t != zero)
        assert p == 2*a-lost >= a+b
        assert all(a >= m-1 for m in mult)
        tx = sum(ordered[plus[x][v]] for v in A)
        assert tx == j + sum(mult)
        assert p*p >= 4*max(tx-3*j+2, 0)
        U = {minus[x][y] for y in B}
        neg = {minus[y][x] for y in B}
        inside, paired = len(U & H), len((U & neg) - H)
        assert p == 2*inside + paired
        assert tx-(2*j-1) <= inside**2 + paired
        assert p*p >= 4*max(tx-2*j, 0)
        assert sum(max(m-2, 0) for m in mult) <= sum(len(N[v])-1 for v in N[x])
        if inherited is not None:
            check_links(A, x, plus, minus, N, r, stats)
        stats["loss at multiplicity 2"] += lost
        ab += a*b
        Q.append(q)
        P.append(p)
    T = E-3*j*j+2*j
    sizes = [len(R) for t, R in r.items() if t != zero]
    assert sum(q*q for q in Q) >= sum(q*(q-1) for q in Q) >= sum(m*max(m-2, 0) for m in sizes) >= T
    assert sum(p*p for p in P) >= 4*ab >= 4*sum(m*(m-1) for m in sizes if m >= 3) >= 4*T
    V = max(Fraction(j**4, E), inherited) if inherited is not None else min(S, D)
    assert j <= V <= min(S, D) and E*V >= j**4
    for f, losses, deficit in ((1, Q, dp), (2, P, dm)):
        assert max(losses) >= layer(j, V, f)
        assert deficit >= sum(layer(i, V, f) for i in range(2, j+1))
    assert max(P) >= layer(j, V, 2, True)
    assert dm >= sum(layer(i, V, 2, True) for i in range(2, j+1))
    assert 9*j*S*dm**2 >= 4*max(j*j-2*S, 0)**3
    if j >= 2:
        assert D >= j
        assert max(Q) >= nonzero_layer(j, D)
        assert dp >= sum(nonzero_layer(i, D) for i in range(2, j+1))
        z = max(j*(j-1)-2*(D-1), 0)
        assert 9*(2*j-1)**2*(D-1)*dp**2 >= 4*(j-1)*z**3
        assert 9*(j-1)*(D-1)*dp**2 >= z**3
        stats["positive nonzero-difference bound"] += int(z > 0)
    if 64*D <= j*j:
        assert 512*D*dp**2 >= 13*j**5
        stats["small D"] += 1
    if 64*S <= j*j:
        assert 128*S*dm**2 >= 13*j**5
        stats["small S"] += 1
    stats["subsets"] += 1
    stats["deletions"] += j
    stats["V < both"] += int(V < min(S, D))
    stats["proper subset needed"] += int(V*E > j**4 and inherited is not None)
    stats["positive rounded sum"] += int(layer(j, V, 1) > 0)
    stats["multiple diagonals"] += int(len({plus[x][x] for x in A}) < j)
    if inherited is None:
        if symmetric_example:
            assert S == D == j*j//2-1 and dp == j//2+1
        print("k S D delta+ delta- k^2-64D k^2-64S", j, S, D, dp, dm, j*j-64*D, j*j-64*S)
    return V


def box(*dims):
    return list(product(*(range(m) for m in dims)))


def run():
    tiny = Counter()
    for mods in [(2, 2, 2), (2, 4), (3, 3), (2, 6), (0,)]:
        points = box(*mods) if mods != (0,) else box(10)
        ops = tables(mods, points)
        V = [0]
        for mask in range(1, 1 << len(points)):
            A = [i for i in range(len(points)) if mask & (1 << i)]
            inherited = max(V[mask ^ (1 << i)] for i in A)
            V.append(examine(A, *ops, tiny, inherited))
        if mods == (2, 6):
            # H = {0} x C6 and z = (1,0) occupy indices 0,...,6.
            assert V[127] == V[125] == Fraction(648, 67)
            for val in (12, V[127], Fraction(2401, 253)):
                print("H+point V and original rounded sums", val,
                      *(sum(layer(i, val, f) for i in range(2, 8)) for f in (1, 2)))
        print("exhaustive", mods, len(V)-1)
    print("exhaustive totals", dict(sorted(tiny.items())))
    large = Counter()
    symmetric = [(s*x,) for s in (-1, 1) for x in (1, 3, 10, 100, 1000, 10000, 100000, 1000000)]
    for mods, points in [
        ((2,)*6, box(*([2]*6))),
        ((66,), box(65)),
        ((12, 20), list(product((0, 1, 2, 4, 5, 9), range(20)))),
        ((13, 40), list(product((0, 1, 3, 9), range(40)))),
        ((13,)*3, list(product((0, 1, 3, 9), repeat=3))),
        ((12,)*2, list(product((0, 1, 2, 4, 5, 9), repeat=2))),
        ((0,), symmetric),
        ((0,), [(2**i,) for i in range(20)])]:
        print("targeted", mods)
        examine(list(range(len(points))), *tables(mods, points), large,
                symmetric_example=points is symmetric)
    print("targeted totals", dict(sorted(large.items())))
    print("PASS for these finite inputs only")


if __name__ == "__main__":
    run()
