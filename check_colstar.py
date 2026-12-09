"""Exact count for the colouring `L221.colStar` that the Lean upper bound uses, against the two
Lean-proved bounds  n^2/616 - 7(n+1) <= M(n)  and  #mono(colStar) <= n^2/616 + 12(n+1).

colStar n x: even x is blue (true) iff 8n <= 77x <= 38n; odd x is blue iff 10n <= 77x.
Counts ordered solutions (x, y, z) in [1, n]^3 of 2x + 2y = z with all three colours equal.
"""
import sys
import numpy as np


def col_star(n):
    x = np.arange(n + 1, dtype=np.int64)
    even = (x % 2 == 0)
    blue_even = (8 * n <= 77 * x) & (77 * x <= 38 * n)
    blue_odd = (10 * n <= 77 * x)
    return np.where(even, blue_even, blue_odd)


def mono(n, col):
    cnt = 0
    xs = np.arange(1, n + 1, dtype=np.int64)
    for y in range(1, n + 1):
        z = 2 * xs + 2 * y
        ok = z <= n
        if not ok.any():
            break
        zz = np.where(ok, z, 1)
        cnt += int(np.sum(ok & (col[xs] == col[y]) & (col[zz] == col[y])))
    return cnt


if __name__ == "__main__":
    ns = list(map(int, sys.argv[1:])) or [1, 2, 10, 77, 100, 616, 1000, 1540, 3080, 6160, 10007]
    for n in ns:
        k = mono(n, col_star(n))
        lo = n * n / 616 - 7 * (n + 1)
        hi = n * n / 616 + 12 * (n + 1)
        ok = lo <= k <= hi
        print(f"n={n:6d}  mono(colStar)={k:10d}  n^2/616={n * n / 616:13.2f}  "
              f"(mono - n^2/616)/n = {(k - n * n / 616) / max(n, 1):+.4f}  within Lean bounds: {ok}",
              flush=True)
        assert ok
