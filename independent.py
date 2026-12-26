"""Independent finite audit of the square-grid results. Python 3.10+, no imports
from the construction or its checker. Run with python3 -B independent.py.

A path in the row recurrence is one fort, allowing the empty fort until the
last step. Counts are exact. Neighborhoods of equivalent histories are
merged, with no assumption of minimality. A second, coordinate-based test
simulates propagation and also checks some placement optima from scratch.
"""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product


def require(condition, what):
    if not condition:
        raise AssertionError(what)


def neighborhoods(n):
    """Return number of nonempty forts and all distinct closed neighborhoods.

    The state holds the last two fort rows and the neighborhood rows
    strictly above the second one. Only these two fort rows affect all
    future tests. For a missing cell with c neighbors so far, the next row
    bit must be 0 for c=0, 1 for c=1, and is free otherwise. Cells in the
    fort impose no restrictions. The two exterior rows are zero.
    """
    rows = range(1 << n)
    histories = {(0, row): {0: 1} for row in rows}
    for i in range(n):
        fresh = defaultdict(dict)
        for (prev, row), counts in histories.items():
            left = (row << 1) % (1 << n)
            right = row >> 1
            required = forbidden = 0
            for j in range(n):
                bit = 1 << j
                if not row & bit:
                    c = sum(bool(r & bit) for r in (left, right, prev))
                    if c == 0:
                        forbidden |= bit
                    if c == 1:
                        required |= bit
            for below in rows if i < n - 1 else (0,):
                if below & forbidden or required & ~below:
                    continue
                block = (prev | row | below | left | right) << (n * i)
                target = fresh[row, below]
                for prefix, count in counts.items():
                    key = prefix | block
                    target[key] = target.get(key, 0) + count
        histories = fresh
    all_masks = set().union(*histories.values())
    all_masks.remove(0)
    return sum(sum(d.values()) for d in histories.values()) - 1, all_masks


def grid(n):
    sites = list(product(range(1, n + 1), repeat=2))
    return {v: {w for w in sites if sum(abs(a-b) for a, b in zip(v, w)) == 1}
            for v in sites}


def observes(graph, devices):
    seen = set(devices)
    for v in tuple(seen):
        seen.update(graph[v])
    while True:
        new = set()
        for v in seen:
            missing = graph[v] - seen
            if len(missing) == 1:
                new.update(missing)
        if not new:
            return len(seen) == len(graph)
        seen.update(new)


def mask(n, sites):
    return sum(1 << ((r-1)*n + c-1) for r, c in set(sites))


# One-based coordinates, encoded as decimal pairs in installation order.
ORDER = {
    4: [11,13,22,23,12,24,32,33,14,21,31,34,41,43,42,44],
    5: [11,14,23,12,24,32,21,25,33,15,34,45,22,41,43,44,42,54,51,55,52],
    6: [12,15,21,24,33,23,26,34,22,43,32,42,51,44,52,56,
        11,61,45,25,54,35,55,16,65,53,66,62],
}

# Occupied columns in each row of the lower certificates, before reflection.
PATTERNS = {
    4: [(0,2,3,0), (34,4,1,12)],
    5: [(0,3,234,3,0), (123,12,15,45,345)],
    6: [(1,4,345,234,3,6), (12,15,4,3,26,56),
        (3456,456,156,126,123,1234), (3456,456,156,126,123,1234)],
}


def lower_certificates(n, g, blocks, m, d, overlap):
    counts = dict.fromkeys(g, 0)
    tests = 0
    for spec in PATTERNS[n]:
        s = frozenset((i, int(j)) for i, digits in enumerate(spec, 1)
                      for j in str(digits) if j != "0")
        for occupied in {s, frozenset((i,n+1-j) for i,j in s)}:
            require(not observes(g, occupied), (n, occupied))
            vacant = g.keys() - occupied
            v = mask(n, vacant)
            require(any(b & v == b for b in blocks), (n, "missing obstruction"))
            for x in vacant:
                counts[x] += 1
            tests += 1
    require((tests, max(counts.values())) == (m, d), (n, "vacancy"))
    main = mask(n, (x for x in g if abs(x[0]-x[1]) <= 1))
    anti = mask(n, (x for x in g if abs(sum(x)-n-1) <= 1))
    require({main, anti} <= blocks and (main & anti).bit_count() == overlap,
            (n, "bands"))


def prefixes(n, g, blocks):
    m, d, share, cut = {4:(4,3,4,6), 5:(3,2,5,10), 6:(8,5,4,10)}[n]
    lower_certificates(n, g, blocks, m, d, share)
    order = [divmod(z, 10) for z in ORDER[n]]
    require(len(set(order)) == len(order) and set(order) <= g.keys(), n)
    limit = 3*n-2
    split = 2*cut-share
    require(m*cut == split*d and len(order) == split+2*(limit-cut), n)
    margins = []
    for cap in (1, 2, 3):
        chain = order[:split]*cap + order[split:]*cap
        layers = [0]*cap
        installed = 0
        for t in range(1, limit*cap+1):
            cost = max((m*t+d-1)//d, 2*t-share*cap)
            while installed < cost:
                bit = mask(n, [chain[installed]])
                slot = next(i for i, level in enumerate(layers) if not level & bit)
                layers[slot] |= bit
                installed += 1
            margin = min(sum((level & b).bit_count() for level in layers) for b in blocks)
            require(margin == t, (n, cap, t, margin))
            if cap == 1:
                margins.append(margin)
    print(f"{n}x{n} unit-cap margins {margins}, caps 2 and 3 also exact")


def every_placement_four(g, blocks):
    """Test every binary placement directly. Track the exact minimum
    deletion distance by removing one more unit from a smaller placement."""
    top = 16
    dist = [0] * (1 << top)
    best = [top+1] * (top+1)
    for z in range(1 << top):
        sites = [v for j, v in enumerate(g) if (z >> j) & 1]
        if observes(g, sites):
            dist[z] = 1 + min(dist[z ^ (1 << j)] for j in range(top) if (z >> j) & 1)
        require(dist[z] == min((z & b).bit_count() for b in blocks), ("4x4", z))
        for t in range(1, dist[z]+1):
            best[t] = min(best[t], len(sites))
    require(best[1:] == [2,3,4,6,7,8,10,12,14,16]+[top+1]*6, best)
    print("4x4 all 65536 binary placements, optima", best[1:11])


def multiset_search(n, g):
    """Brute force in increasing cost, including repeated installations.
    The empty placement fails, as does deleting all devices."""
    @lru_cache(maxsize=20000)
    def wins(s):
        return observes(g, s)

    def optimum(t):
        for size in range(t, 6):
            for candidate in combinations_with_replacement(g, size):
                if all(wins(s) for s in combinations(candidate, size-t+1)):
                    return size
        raise AssertionError(n)
    values = [optimum(t) for t in range(1, 4)]
    require(values == {4:[2,3,4], 5:[2,3,5], 6:[2,4,5]}[n], (n, values))
    print(f"{n}x{n} unrestricted search for k=0,1,2 gives {values}")


def five_site_comparison(g):
    """Check the distinction in Section 3 by two independent tests."""
    stalled = {(3, 2), (4, 4), (2, 6)}
    fort = {divmod(v, 10) for v in (12, 13, 21, 24, 35, 41, 46, 52, 55, 63, 64)}
    require(fort <= g.keys() and len(fort) == 11, "fort coordinates")
    require(all(len(g[v] & fort) != 1 for v in g.keys() - fort), "fort rule")
    require(all(not ((g[v] | {v}) & fort) for v in stalled), "missed fort")
    require(not observes(g, stalled), "failed triple")
    published = sorted(stalled | {(2, 4), (6, 5)})
    losses = [set(t) for t in combinations(published, 3) if not observes(g, t)]
    require(losses == [stalled], "comparison with Example 2")
    first = [divmod(z, 10) for z in ORDER[6]]
    for length, survivors in ((5, 3), (7, 4)):
        require(all(observes(g, t) for t in combinations(first[:length], survivors)),
                (length, "initial groups"))
    print("6x6 comparison fort verified, first five and seven sites pass")


def example(g):
    eight = [(1,2),(1,5),(2,1),(2,4),(3,3),(2,3),(2,6),(3,4)]
    ten = eight + [(2,2),(4,3)]
    require(ten == [divmod(z, 10) for z in ORDER[6][:10]], "example order")
    for units, need in [(eight, 4), (ten, 5)]:
        wins = sum(observes(g, s) for s in combinations(units, need))
        require(wins == (70 if need == 4 else 252), (need, wins))
        losing = next(s for s in combinations(units, need-1) if not observes(g, s))
        print(f"6x6 all {wins} groups of {need} succeed, one smaller failure {losing}")


def main():
    for n in range(2, 7):
        g = grid(n)
        total, blocks = neighborhoods(n)
        print(f"{n}x{n} {total} forts, {len(blocks)} distinct neighborhoods")
        require(min(map(int.bit_count, blocks)) == 3*n-2, (n, "threshold"))
        for length in range(1, n+1):
            for start in range(n-length+1):
                strip = ((1 << (n*length))-1) << (n*start)
                require(min((b & strip).bit_count() for b in blocks) >= 3*length-2,
                        (n, start, length))
        if n >= 4:
            require(len(blocks) == {4:27, 5:370, 6:5692}[n], n)
            prefixes(n, g, blocks)
            multiset_search(n, g)
        if n == 4:
            every_placement_four(g, blocks)
        if n == 6:
            five_site_comparison(g)
            example(g)


if __name__ == "__main__":
    main()
