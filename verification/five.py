"""Exact independent audit for LICS 2026, Conjecture 36.

The graph has all ten independent pair dice. The policy looks at four of
them. Integrating ignored dice contributes one; used dice are partitioned
into equiprobable bins, grouped by the Boolean outcome of each threshold.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

if not __debug__:
    raise SystemExit("Python assertions must be enabled")


people = tuple(range(5))
edges = tuple(combinations(people, 2))
tri = edges[0], (0, 2), (1, 2)
pair = (3, 4)
active = (*tri, pair)
assert len(edges) == 10 and len(set(active)) == 4 and set(active) <= set(edges)
seen = {i: tuple(e for e in edges if i in e) for i in people}
assert all(len(v) == 4 for v in seen.values())


def policy(i, own):
    """True on H. Access only the player's own four rolls."""
    assert set(own) == set(seen[i])
    if i == 3 or i == 4:
        return own[pair] < 2254
    return all(own[e] >= 7 for e in tri if i in e)


bins = {e: ((0, 7), (7, 13)) for e in tri}
bins[pair] = ((0, 2254), (2254, 2197))
total = 20**3 * 4451
counts = [0, 0]
tallies = [0] * 6
for cube in product(*(bins[e] for e in active)):
    rolls = {e: -1 for e in edges}
    rolls.update({e: box[0] for e, box in zip(active, cube)})
    hit = tuple(policy(i, {e: rolls[e] for e in seen[i]}) for i in people)
    weight = prod(size for _, size in cube)
    tallies[sum(hit)] += weight
    if all(hit):
        counts[1] += weight
    if not any(hit):
        counts[0] += weight
assert sum(tallies) == total
assert counts == [4952038, 4952038]
v = Q(min(counts), total)
assert v == Q(2476019, 17804000)
print("K5: edges = 10; active = 4; cells = 16; common denominator =", total)
print("Counts by number of H from 0 to 5:", tallies)
print("Worst-case success:", v)


def f(t):
    return t**3 - 3*t + 1


# f decreases strictly on [0,1]. The Lean proof checks that fact.
r = Q(1389, 4000)
assert 0 < r < 1 and f(r) == Q(7826869, 64000000000) > 0
upper = (1-r)**3 / 2
gap = v - upper
assert gap == Q(4696141919, 569728000000000) > 0
print("r =", r, "and f(r) =", f(r))
print("Published beta/2 is strictly below", upper)
print("Certified strict improvement exceeds", gap)

