"""PMU placements, one-based rows and columns. Python 3.10+, no dependencies.

Use exact_runs for sides 4, 5 and 6. The general functions yield sparse
(row, column, count) contributions. Add repeated contributions at a site.
"""
from math import isqrt

# Row-major zero-based indices within each layer. The first number is the
# breakpoint in demand units. The next two are numerator and denominator.
DATA = {
    4: (6, 4, 3, [0, 2, 5, 6, 1, 7, 9, 10],
        [3, 4, 8, 11, 12, 14, 13, 15]),
    5: (10, 3, 2, [0, 3, 7, 1, 8, 11, 5, 9, 12, 4, 13, 19, 6, 15, 17],
        [18, 16, 23, 20, 24, 21]),
    6: (10, 8, 5, [1, 4, 6, 9, 14, 8, 11, 15, 7, 20, 13, 19, 24, 21, 25, 29],
        [0, 30, 22, 10, 27, 16, 28, 5, 34, 26, 35, 31]),
}


def require(n, t, cap):
    if type(n) is not int or type(t) is not int or n < 2 or t < 1:
        raise ValueError("use integer side n >= 2 and demand t = failures + 1 >= 1")
    if cap is not None:
        if type(cap) is not int or cap < 1:
            raise ValueError("site capacity must be a positive integer")
        if t > cap * (3*n-2):
            raise ValueError("demand exceeds capacity of a diagonal band")


def exact_runs(n, t, cap=None):
    """An optimum for side 4, 5 or 6, compressed even for large demands."""
    require(n, t, cap)
    if n not in DATA:
        raise ValueError("exact lists are for sides 4, 5 and 6")
    a, num, den, low, tail = DATA[n]
    covered = t if cap is None else min(t, a*cap)
    for block, count in [(low, (num*covered+den-1)//den), (tail, 2*(t-covered))]:
        q, r = divmod(count, len(block))
        for index, site in enumerate(block):
            mult = q + (index < r)
            if mult:
                yield site//n + 1, site%n + 1, mult


def weighted_runs(n, t):
    """Uncapped construction from the weighted strips theorem."""
    require(n, t, None)
    q, r = divmod(t, 6*n)
    prefix = min(n, (r+13)//6) if r else 0
    for i in range(1, (n if q else prefix)+1):
        for j in range(1, n+1):
            special = (i <= 2 or i >= n-1 or j in (1, n)
                       or abs(j-i) <= 2 or abs(i+j-n-1) <= 2)
            yield i, j, (q+(i <= prefix))*(10 if special else 1)


def one_layer(n, t):
    """Distinct sites. Emits each (row, column) at most once."""
    require(n, t, 1)
    p, h = (t+4)//3, isqrt(n)
    if p < 40 or h < 40:
        for i in range(1, p+1):
            for j in range(1, n+1):
                yield i, j
        return
    lo = 1
    while lo <= p:
        left = p-lo+1
        length = h if left >= 2*h else left
        hi = lo+length-1
        width = (length+1)//2 + 2
        start = max(3, lo)
        intervals = [(1, 1), (n, n), (lo-2, hi+2), (n-1-hi, n+3-lo)]
        for i in range(lo, hi+1):
            for j in range(1, n+1):
                if (start <= i < start+width or
                        any(a-8*length <= j <= b+8*length for a, b in intervals)):
                    yield i, j
        lo = hi+1


def capped_runs(n, t, cap):
    """General b-site construction, full layers followed by one partial layer."""
    require(n, t, cap)
    q, r = divmod(t, 3*n-2)
    if q:
        for i, j in one_layer(n, 3*n-2):
            yield i, j, q
    if r:
        for i, j in one_layer(n, r):
            yield i, j, 1


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("side", type=int)
    parser.add_argument("failures", type=int)
    parser.add_argument("--cap", type=int, default=None)
    args = parser.parse_args()
    side, demand, limit = args.side, args.failures+1, args.cap
    try:
        require(side, demand, limit)
    except ValueError as error:
        parser.error(str(error))
    if side in DATA:
        result = exact_runs(side, demand, limit)
    elif limit is None:
        result = weighted_runs(side, demand)
    else:
        result = capped_runs(side, demand, limit)
    print("row,column,units")
    for row in result:
        print(*row, sep=",")

