"""Exact-arithmetic examples accompanying the general Lean proofs. Python 3."""
from fractions import Fraction as Q
from itertools import combinations


def walk(seed, fractions, steps):
    pts = list(seed)
    for k in range(steps):
        a = fractions[k % len(fractions)]
        assert 0 < a < 1
        pts.append(tuple((1 - a) * x + a * y for x, y in zip(pts[k], pts[k+1])))
    return pts


def area(a, b, c):
    return (b[1]-a[1])*(c[0]-a[0]) - (b[0]-a[0])*(c[1]-a[1])


def right_of(p, i, q):
    return area(p[i], p[i+1], q)


def interior_overlap(p, i, j):
    """Test open parameter intervals on collinear strokes, including a constant later stroke."""
    if right_of(p, i, p[j]) or right_of(p, i, p[j+1]):
        return False
    coord = 0 if p[i][0] != p[i+1][0] else 1
    a = p[i][coord]
    delta = p[i+1][coord] - a
    u, v = [Q(q[coord]-a, delta) for q in p[j:j+2]]
    return max(u, v) > 0 and min(u, v) < 1


def failures(seed, schedule):
    n = len(seed)
    signs = [area(a, b, c) for a, b, c in combinations(seed, 3)]
    assert min(signs) >= 0 and max(signs) > 0
    end = (n-2)**2 + n
    p = walk(seed, schedule, end+2)
    bad = []
    for i in range(end):
        h = [right_of(p, i, q) for q in p[i+2:i+n]]
        assert min(h) >= 0
        full = min(h) > 0
        turns = h[0] > 0 and h[-1] > 0
        clean = (p[i] != p[i+1] and not interior_overlap(p, i, i+n-1)
                 and not interior_overlap(p, i, i+n))
        assert full == turns == clean
        if not full:
            bad.append(i)
    return bad


def check_geometry():
    schedules = [[Q(1,2)], [Q(1,9), Q(5,6), Q(1,4), Q(1,2)]]
    square = [(-1,-1), (-1,1), (1,1), (1,-1)]
    p = walk(square, schedules[0], 80)
    assert p[4:8] == [(-1,0), (0,1), (1,0), (0,Q(-1,2))]
    assert [j-2 for j in range(4,83) if right_of(p, 3, p[j])*right_of(p, 3, p[j+1]) <= 0] == [2,4,5]
    for n in range(4,13):
        t = (n-2)**2
        examples = [
            ([(0,0), (0,1)] + [(1,0)]*(n-2), t-1),
            ([(0,-1)] + [(i,0) for i in range(1,n)], t-2),
            ([(i,-i*i) for i in range(n)], None),
        ]
        for seed, expected in examples:
            f, g = [failures(seed, a) for a in schedules]
            assert f == g
            assert (f[-1] if f else None) == expected


def check_sharpness():
    for n in range(2,21):
        m = n//2
        c = n-m
        b = (n-1)**2//2+1
        for delta in (Q(1,2), Q(1,5), Q(2,7)):
            p = walk([(0,)]*c + [(1,)]*m, [delta,1-delta], b)
            assert abs(p[b-1][0]-p[b-1+m][0]) == 1
            p = walk([(1,)] + [(0,)]*c + [(1,)]*(m-1), [delta], b)
            assert abs(p[b][0]-p[b+m][0]) == 1-delta**m


if __name__ == "__main__":
    check_geometry()
    check_sharpness()
    print("Exact checks passed for square contacts, return tests, last failures and diameter bounds.")
