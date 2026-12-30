"""Exact checks of the finite results. Run with Python 3.10 or later.

No data files or external packages are needed. The table uses total score.
The independent subset recursion allows every nonempty independent response.
"""
from functools import cache
from math import log


def subsets(s):
    u = s
    while u:
        yield u
        u = (u - 1) & s


def literal(left, right):
    """Play on labelled vertices. No dominance rule for Painter is used."""
    a = (1 << left) - 1
    b = ((1 << right) - 1) << left

    @cache
    def game(s):
        return max((m.bit_count() +
                    min(game(s ^ i) for i in subsets(m)
                        if not (i & a and i & b))
                    for m in subsets(s)), default=0)

    return game(a | b)


def all_marks(t, x, y):
    """Take either full side of a two-sided mark."""
    return max(u + v + min(t[x-u][y], t[x][y-v])
               for u in range(1, x+1) for v in range(1, y+1))


def threshold(t, x, y):
    """Merge the two decreasing lists of scores after one reply.

    For a threshold h, mark the largest u and v leaving at least h
    under both replies. Every optimum has h equal to one child score.
    Each change of threshold advances one of the two pointers.
    """
    u = v = 0
    best = 0
    while u < x or v < y:
        a = t[x-u-1][y] if u < x else -1
        b = t[x][y-v-1] if v < y else -1
        u += a >= b
        v += b >= a
        if u and v:
            best = max(best, u + v + max(a, b))
    return best


def table(total):
    t = [[x] + [0]*(total-x) for x in range(total+1)]
    for s in range(1, total+1):
        t[0][s] = s
        for y in range(1, s//2+1):
            x = s-y
            z = threshold(t, x, y)
            t[x][y] = t[y][x] = z
            assert z > max(t[x-1][y], t[x][y-1])
            if s <= 60:
                assert z == all_marks(t, x, y)
        for y in range(s//2+1):
            x = s-y
            if s <= 10:
                assert t[x][y] == literal(x, y)
            if x-y >= 2:
                assert t[x][y] <= t[x-1][y+1]
    return t


def verify(t, lim):
    def d(n):
        return 4*n - t[n][n]

    count = 0
    widths = []
    for n in range(lim):
        assert d(n) == count
        ties = [j for j in range(n+1) if t[n+j][n-j] == t[n][n]]
        assert ties == list(range(len(ties)))
        widths.append(ties[-1])
        count += len(ties) == 1
        assert d(n+1) == count
        assert t[n+1][n+1] == t[n+1][n] + 2
    for b in range(lim//2+1):
        bad = 0
        for i in range(lim-2*b):
            bad += widths[i+b] < b
            assert bad <= 2*b*d(i+1+2*b)
    return widths


def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks.")
    lim = 400
    t = table(2*lim)
    widths = verify(t, lim)
    print("Unique half-orders below 400")
    print([i for i, w in enumerate(widths) if not w])
    print("n, score, gap, leading estimate, greatest optimal shift")
    for n in (2, 3, 4, 5, 8, 10, 16, 20, 32, 40, 50, 64, 100, 128, 200, 256, 300, 399):
        value = t[n][n]
        print(n, value, 4*n-value, round((n*log(n)**2/3)**(1/3), 3), widths[n])
    print("Widths below 64")
    print(widths[:64])
    print("Checked every order through", 2*lim)


if __name__ == "__main__":
    main()
