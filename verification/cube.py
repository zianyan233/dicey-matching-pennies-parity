"""Independent finite checks for the three-player upper-bound proof.

Enumerate every ordered pair of subsets of the binary cube, not just
ones realizable by local strategies.  Uniformly handle every bias in a
five-point test grid, including degenerate laws.  The real-parameter
claim is the separate Lean theorem Dicey.cube_bound.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod

if not __debug__:
    raise SystemExit("Python assertions must be enabled")

points = tuple(product((0, 1), repeat=3))
sets = tuple(tuple(x for i, x in enumerate(points) if mask >> i & 1)
             for mask in range(256))


def far(x, y):
    return sum(a != b for a, b in zip(x, y)) >= 2


def separating_axis(a, b):
    for i in range(3):
        if all(x[i] != y[i] for x in a for y in b):
            return i
    raise AssertionError((a, b))


def project(x, i):
    return x[:i]+x[i+1:]


def beta(t):
    return 3*t*t-2*t**3


pairs = []
wide = []
for i, a in enumerate(sets):
    for j, b in enumerate(sets):
        if not all(far(x, y) for x in a for y in b):
            continue
        pairs.append((i, j))
        if len(a) > 1 and len(b) > 1:
            assert len(a) == len(b) == 2
            k = separating_axis(a, b)
            assert not ({project(x, k) for x in a} & {project(y, k) for y in b})
            wide.append((i, j, k))

lo = Q(1389, 4000)
assert lo**3-3*lo+1 > 0 and beta(lo) > Q(1, 4)
grid = (Q(0), Q(1, 5), Q(1, 2), Q(4, 5), Q(1))
count = 0
for p in product(grid, repeat=3):
    weights = {x: prod(t if bit else 1-t for bit, t in zip(x, p)) for x in points}
    mass = tuple(sum((weights[x] for x in a), Q(0)) for a in sets)
    assert sum(weights.values()) == 1
    for i, j in pairs:
        count += 1
        assert min(mass[i], mass[j]) <= beta(lo)
    for i, j, k in wide:
        s = p[k] if sets[i][0][k] else 1-p[k]
        assert (1-s)*mass[i]+s*mass[j] <= s*(1-s) <= Q(1, 4)
    for x in points:
        u, v, w = (t if bit else 1-t for bit, t in zip(x, p))
        opposite = sum(weights[y] for y in points if far(x, y))
        assert opposite == 1-u*v-u*w-v*w+2*u*v*w
print("Cube family pairs:", len(sets)**2, "away:", len(pairs), "wide:", len(wide))
print("Exact weighted checks:", count, "on", len(grid)**3, "laws")
