"""Independent finite checks. Run with python3 -B check.py in this directory.

The main verification explores reached observations directly by inserting
sensors. It needs neither an optimization library nor a list of forts.
"""
from collections import Counter
from itertools import combinations
import design


def check(ok, info):
    if not ok:
        raise AssertionError(info)


def graph(n):
    cells = [(i, j) for i in range(n) for j in range(n)]
    return [[v for v, (x, y) in enumerate(cells)
             if abs(i-x)+abs(j-y) == 1] for i, j in cells]


def failures(n):
    adj = graph(n)
    v = range(len(adj))
    full = (1 << len(adj))-1
    hood = [sum(1 << u for u in row) for row in adj]
    stars = [hood[i] | 1 << i for i in v]

    def propagate(seen):
        while seen != full:
            before = seen
            for i in v:
                if seen >> i & 1:
                    unseen = hood[i] & ~seen
                    if unseen.bit_count() == 1:
                        seen |= unseen
            if before == seen:
                break
        return seen

    reached = {0}
    work = [0]
    bad = set()
    while work:
        seen = work.pop()
        safe = 0
        for i, star in enumerate(stars):
            if not star & ~seen:
                safe |= 1 << i
                continue
            nxt = propagate(seen | star)
            if nxt != full and nxt not in reached:
                reached.add(nxt)
                work.append(nxt)
        # All of these sites can be occupied simultaneously without success.
        bad.add(safe)
    return bad


# Independent lower certificates. An X denotes a site at which any number
# of PMUs may survive without completing observation.
LOWER = {
    4: [(1, ".... .X.. ..X. ...."), (1, "..XX ...X X... XX..")],
    5: [(1, "..... ..X.. .XXX. ..X.. ....."), (1, "XXX.. XX... X...X ...XX ..XXX")],
    6: [(1, "X..... ...X.. ..XXX. .XXX.. ..X... .....X"),
        (1, "XX.... X...X. ...X.. ..X... .X...X ....XX"),
        (2, "..XXXX ...XXX X...XX XX...X XXX... XXXX..")],
}


def exact(n, num, den, overlap):
    bad = failures(n)
    nv = n*n
    v = range(nv)
    excluded = []
    for mult, string in LOWER[n]:
        rows = string.split()
        for s in sorted({"".join(rows), "".join(r[::-1] for r in rows)}):
            check(len(s) == nv and set(s) <= set("X."), s)
            mask = sum(1 << j for j, c in enumerate(s) if c == "X")
            check(any(mask & ~failed == 0 for failed in bad), (n, s, "succeeds"))
            excluded.extend([mask]*mult)
    check(len(excluded) == num, n)
    check(max(sum(1-(a >> i & 1) for a in excluded) for i in v) == den, n)
    limit = 3*n-2
    previous = Counter()
    margins = []
    for t in range(1, limit+1):
        runs = list(design.exact_runs(n, t, 1))
        check(all(1 <= i <= n and 1 <= j <= n and k == 1 for i, j, k in runs), runs)
        sensors = Counter((i-1)*n+j-1 for i, j, k in runs)
        cost = max((num*t+den-1)//den, 2*t-overlap)
        check(len(sensors) == len(runs) == cost and not (previous-sensors), (n, t))
        previous = sensors
        board = sum(1 << i for i in sensors)
        margin = min((board & ~a).bit_count() for a in bad)
        check(margin == t, (n, t, margin))
        margins.append(margin)
    for cap in [None, 2, 5, 19]:
        last = Counter()
        for t in range(1, (cap or 5)*limit+1):
            dist = Counter()
            for i, j, k in design.exact_runs(n, t, cap):
                dist[(i-1)*n+j-1] += k
            cost = (num*t+den-1)//den
            if cap:
                cost = max(cost, 2*t-cap*overlap)
                check(max(dist.values()) <= cap, (n, t, cap))
            check(sum(dist.values()) == cost and not (last-dist), (n, t, cap))
            last = dist
            if cap in (None, 2):
                check(all(sum(c for j, c in dist.items() if not (a >> j & 1)) >= t
                          for a in bad), (n, t, cap))
    print(f"n={n}   failed closed site sets {len(bad)}   lower {num}/{den}   "
          f"unit-cap margins {margins}")


def diagonals(n):
    # A separate fort check using neighbor lists, no propagation.
    adj = graph(n)
    bands = []
    for k in range(n+2):
        fort = set()
        for a in range(n*n):
            i, j = divmod(a, n)
            if k in (abs(i-j), min(i+j+2, 2*n-i-j)):
                fort.add(a)
        check(fort and all(len(fort.intersection(row)) != 1
                           for a, row in enumerate(adj) if a not in fort), (n, k))
        bands.append(fort.union(*(adj[i] for i in fort)))
    check(len(bands[0]) == len(bands[-1]) == 3*n-2, n)
    check(all(sum(i in s for s in bands[::3]) <= 2 for i in range(n*n)), n)


def sample():
    for n in range(2, 24):
        diagonals(n)
    for n in (2, 3, 4):
        small_board(n)
    test_slab()


def small_board(n):
    # Independently test every raw interval and every demand on every fort.
    adj = graph(n)
    menus = [set((i-1)*n+j-1 for i, j in design.one_layer(n, t))
             for t in range(1, 3*n-1)]
    masks = [sum(1 << x for x in row) for row in adj]
    seen = 0
    for a in range(1, 1 << (n*n)):
        if any(not (a >> j & 1) and (row & a).bit_count() == 1
               for j, row in enumerate(masks)):
            continue
        seen += 1
        band = {i for i in range(n*n) if a >> i & 1 or a & masks[i]}
        for i in range(n):
            for j in range(i+1, n+1):
                hits = sum(i*n <= v < j*n for v in band)
                check(hits >= 3*(j-i)-2, (n, a, i, j))
        check(all(len(menu & band) >= t for t, menu in enumerate(menus, 1)), a)
    print(f"side {n}   direct forts {seen}   all raw intervals passed")


def test_slab():
    # Exercise nontrivial patch geometry without allocating a square board.
    n, t = 4096, 118
    layer = set(design.one_layer(n, t))
    check(all(1 <= i <= 40 and 1 <= j <= n for i, j in layer), "prefix")
    check(len(layer) < 40*n, "guard strips do not cover the full slab")
    N = n + 1
    for k in (0, 1, 43, 571, 1451, 2048, n-20, N):
        hits = 0
        for i in range(1, 41):
            sites = set()
            for x in (i-1, i, i+1):
                if not 1 <= x <= n:
                    continue
                for y in (x-k, x+k, k-x, 2*N-k-x):
                    if 1 <= y <= n:
                        sites.add(y)
                        if x == i:
                            sites.update([y-1, y+1])
            hits += sum((i, j) in layer for j in sites)
        check(hits >= t, (k, hits))
    print("diagonal tests n=2..23 and one large partial slab passed")


if __name__ == "__main__":
    for params in [(4, 4, 3, 4), (5, 3, 2, 5), (6, 8, 5, 4)]:
        exact(*params)
    sample()
    print("All finite checks passed.")

