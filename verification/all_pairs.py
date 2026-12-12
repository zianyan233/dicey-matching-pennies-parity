"""K5 opposed-pennies policies, all 1,024 cells including ignored pair dice."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

if not __debug__:
    raise SystemExit("Re-enable assertions")

V = tuple(range(5))
E = tuple(combinations(V, 2))
neighbors = {i: set(e for e in E if i in e) for i in V}
q = {e: Q(13, 20) if e[1] < 3 else Q(2254, 4451) if e[0] == 3 else Q(1, 2)
     for e in E}


def choice(i, incident):
    assert set(incident) == neighbors[i]
    # The bit represents being above 7/20 for triangle edges and
    # at most 2254/4451 for the remaining player pair's edge.
    if i >= 3:
        return incident[(3, 4)]
    return all(b for e, b in incident.items() if e[1] < 3)


hist = [Q(0) for _ in range(6)]
counter = 0
for values in product((False, True), repeat=len(E)):
    bits = dict(zip(E, values))
    mass = prod(q[e] if b else 1-q[e] for e, b in bits.items())
    count = sum(choice(i, {e: bits[e] for e in neighbors[i]}) for i in V)
    hist[count] += mass
    counter += 1
assert counter == 1024 and sum(hist) == 1
assert hist[0] == hist[5] == Q(2476019, 17804000)
r = Q(1389, 4000)
assert 0 < r < 1 and r**3 - 3*r + 1 > 0
margin = min(hist[0], hist[5]) - (1-r)**3/2
assert margin == Q(4696141919, 569728000000000) > 0
print("K5 cells", counter, "mass", sum(hist))
print("0 to 5 heads:", ", ".join(map(str, hist)))
print("strict lower bound on excess:", margin)
