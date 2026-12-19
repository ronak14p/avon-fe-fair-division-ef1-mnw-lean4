"""Independent allocation enumeration. Utilities and products are exact."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from random import Random
from collections import Counter

counts = Counter()


def bundles(owners, n):
    return tuple(tuple(g for g, j in enumerate(owners) if j == i) for i in range(n))


def outcome(v, a):
    n = len(v)
    matrix = [[sum(row[g] for g in b) for b in a] for row in v]
    u = tuple(matrix[i][i] for i in range(n))
    ef = ef1 = efx = zero = prop = prop1 = True
    active = tuple(g for b in a for g in b)
    for i, row in enumerate(v):
        total = sum(row[g] for g in active)
        outside = max((row[g] for g in active if g not in a[i]), default=0)
        prop &= total <= n*u[i]
        prop1 &= total <= n*(u[i]+outside)
        for j, b in enumerate(a):
            if matrix[i][j] <= u[i]:
                continue
            ef = False
            # Direct deletion tests, including the two conventions for zeroes.
            cuts = [(row[g], sum(row[x] for x in b if x != g)) for g in b]
            ef1 &= any(left <= u[i] for _, left in cuts)
            efx &= all(left <= u[i] for x, left in cuts if x > 0)
            zero &= all(left <= u[i] for _, left in cuts)
    assert not ef or (prop and zero)
    assert not zero or efx
    assert not efx or ef1
    assert not ef1 or prop1
    score = (sum(x > 0 for x in u), prod(x for x in u if x > 0))
    return u, score, sum(u), ef1, efx, zero, matrix


def draft(v, start, hold=False):
    n, m = len(v), len(v[0])
    pool = set(range(m))
    a = [[] for _ in v]
    for k in range(m):
        rank = k-1 if hold and k == m-1 else k
        i = (start+rank) % n
        g = max(pool, key=lambda x: (v[i][x], -x))
        a[i].append(g)
        pool.remove(g)
    return a


def eliminate(v, order):
    a = [[] for _ in v]
    for g in order:
        seen = set()
        while True:
            state = tuple(map(tuple, a))
            assert state not in seen
            seen.add(state)
            u, _, w, fair, _, _, matrix = outcome(v, a)
            assert fair
            f = [next((i for i in range(len(v)) if matrix[i][j] > u[i]), None)
                 for j in range(len(v))]
            if None in f:
                a[f.index(None)].append(g)
                break
            path = []
            j = 0
            while j not in path:
                path.append(j)
                j = f[j]
            new = a.copy()
            for i in path[path.index(j):]:
                new[f[i]] = a[i]
            a = new
            assert outcome(v, a)[2] > w
            counts["rotations"] += 1
    assert sorted(g for b in a for g in b) == list(range(len(order)))
    assert outcome(v, a)[3]
    counts["elimination runs"] += 1


def check(v, allocations):
    n, m = len(v), len(v[0])
    table = [(a, outcome(v, a)) for a in allocations]
    counts["profiles"] += 1
    counts["allocations"] += len(table)
    opt = sum(map(max, zip(*v)))
    assert opt == max(t[2] for _, t in table)
    best = max(t[1] for _, t in table)
    binary = max(map(max, v)) <= 1
    positive = min(map(min, v)) > 0
    if positive:
        R = max(Q(max(col), min(col)) for col in zip(*v))
    for a, (u, score, w, ef1, efx, zero, matrix) in table:
        if positive:
            assert opt <= R*w
        if score == best or binary:
            po = not any(u != s[0] and all(y >= x for x, y in zip(u, s[0]))
                         for _, s in table)
        if score == best:
            counts["MNW maximizers"] += 1
            assert ef1 and po
            if binary:
                assert efx
        if binary:
            counts["binary allocations"] += 1
            efficient = all(v[j][g] == max(row[g] for row in v)
                            for j, b in enumerate(a) for g in b)
            slack = all(max(line) <= x+1 for line, x in zip(matrix, u))
            clean = all(matrix[i][j] <= u[i] or all(v[i][g] for g in b)
                        for i in range(n) for j, b in enumerate(a))
            assert po == efficient == (w == opt)
            assert ef1 == efx == slack
            assert zero == (slack and clean)
            counts["binary EFX without EFX0"] += efx and not zero
    total = sum(map(sum, v))
    for hold in ([False, True] if m == n+1 else [False]):
        trials = [outcome(v, draft(v, t, hold)) for t in range(n)]
        assert all(t[5 if hold else 3] for t in trials)
        assert all(sum(t[0][i] for t in trials) >= sum(row) for i, row in enumerate(v))
        counts["draft runs"] += n
    assert n*max(t[2] for _, t in table if t[3]) >= total
    if n == 2 or (positive and m <= n+1):
        assert n*max(t[2] for _, t in table if t[4]) >= total
        counts["covered EFX profiles"] += 1
    if positive:
        for idx in [3, 4] if n == 2 or m <= n+1 else [3]:
            assert (R+n-1)*opt <= n*R*max(t[2] for _, t in table if t[idx])
    eliminate(v, list(range(m)))


def witnesses():
    for n in range(2, 6):
        all_a = [bundles(p, n) for p in product(range(n), repeat=n)]
        for R in [Q(3, 2), Q(3), Q(17)]:
            flat = [[R]*n] + [[1]*n for _ in range(n-1)]
            table = [outcome(flat, a) for a in all_a]
            for idx in [3, 4, 5]:
                assert {t[2] for t in table if t[idx]} == {R+n-1}
            assert max(t[2] for t in table) == n*R
            counts["flat instances"] += 1
            for d in [2, 10, 1000]:
                C = R-(R-1)/d
                r = (C+R)/2
                tiny = (r-C)/(2*C*n*R)
                spike = [[r]+[R*tiny]*(n-1)] + [[1]+[tiny]*(n-1) for _ in range(n-1)]
                table = [outcome(spike, a) for a in all_a]
                best = max(t[1] for t in table)
                mnw = [t for t in table if t[1] == best]
                opt = max(t[2] for t in table)
                assert opt == r+(n-1)*R*tiny
                assert all(t[5] and C*t[2] < opt <= R*t[2] for t in mnw)
                assert all(t[2] == 1+(R+n-2)*tiny for t in mnw)
                counts["spike instances"] += 1
    # Algebraic checks well beyond the range of enumeration.
    for n in range(2, 101):
        C = n-Q(1, n)
        R = 1+C*n/(n-C)
        assert n*R > C*(R+n-1)
        counts["uncapped limit checks"] += 1


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for n, m, alphabet in [(2, 3, range(4)), (3, 3, range(2)), (3, 4, (1, 3))]:
        allocations = [bundles(o, n) for o in product(range(n), repeat=m)]
        for p in product(alphabet, repeat=n*m):
            check([p[i*m:(i+1)*m] for i in range(n)], allocations)
    rng = Random(1701)
    for n, m in [(2, 7), (3, 6), (4, 5)]:
        allocations = [bundles(o, n) for o in product(range(n), repeat=m)]
        for _ in range(24):
            check([[rng.randrange(1, 21) for _ in range(m)] for _ in range(n)], allocations)
    for _ in range(100):
        v = [[rng.randrange(20) for _ in range(12)] for _ in range(4)]
        eliminate(v, rng.sample(range(12), 12))
    assert counts["rotations"] > 0
    assert outcome([[1, 1, 2]]*2, ((0,), (1, 2)))[3:6] == (True, False, False)
    for n in range(2, 9):
        for _ in range(20):
            scales = [rng.randrange(1, 30) for _ in range(n)]
            w = [rng.randrange(1, 50) for _ in range(4*n+1)]
            v = [[s*x for x in w] for s in scales]
            a = [[] for _ in v]
            mass = [0]*n
            for g in sorted(range(len(w)), key=w.__getitem__, reverse=True):
                i = mass.index(min(mass))
                a[i].append(g)
                mass[i] += w[g]
            runs = [outcome(v, a[k:]+a[:k]) for k in range(n)]
            assert all(t[5] for t in runs)
            assert sum(t[2] for t in runs) == sum(map(sum, v))
            counts["common-ray profiles"] += 1
    example = [[Q(7, 2), Q(1, 36), Q(1, 36)]] + [[1, Q(1, 144), Q(1, 144)]]*2
    rows = [outcome(example, bundles(x, 3)) for x in product(range(3), repeat=3)]
    best = max(t[1] for t in rows)
    assert max(t[2] for t in rows) == Q(32, 9)
    assert {t[2] for t in rows if t[1] == best} == {Q(149, 144)}
    assert max(t[2] for t in rows if t[4]) == Q(7, 2) + Q(2, 144)
    assert Q(32, 9) / Q(149, 144) == Q(512, 149)
    witnesses()
    print("PASS | exact integers and fractions | seed 1701")
    for k, v in sorted(counts.items()):
        print(f"{k}: {v}")
    print("Allocation totals exclude the separate flat and spike suites.")
    print("Finite tests complement the proofs. No inference beyond the checked domains.")


if __name__ == "__main__":
    main()
