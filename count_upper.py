"""Upper bound check: exact number of monochromatic solutions of 2x+2y=z (ordered (x,y), z determined)
for the colouring  even x: - on [0,8n/77), + on [8n/77,38n/77), - after;  odd x: - below 10n/77, + after.
Prints count - n^2/616, which should be O(n)."""
import sys
from fractions import Fraction as F
import numpy as np

def colour(n):
    col = np.zeros(n + 1, dtype=np.int8)
    for x in range(1, n + 1):
        t = F(x, n)
        if x % 2 == 0:
            col[x] = -1 if t < F(8, 77) else (1 if t < F(38, 77) else -1)
        else:
            col[x] = -1 if t < F(10, 77) else 1
    return col

def count(n, col):
    cnt = 0
    xs = np.arange(1, n + 1)
    for y in range(1, n + 1):
        z = 2 * xs + 2 * y
        ok = z <= n
        zz = np.where(ok, z, 1)
        cnt += int(np.sum(ok & (col[xs] == col[y]) & (col[zz] == col[y])))
    return cnt

if __name__ == "__main__":
  for n in map(int, sys.argv[1:]):
    k = count(n, colour(n))
    print(f"n={n:6d}  mono={k:10d}  n^2/616={n*n/616:14.2f}  (mono - n^2/616)/n = {(k - n*n/616)/n:+.4f}", flush=True)
