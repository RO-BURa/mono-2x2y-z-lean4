"""Exact minimum number of monochromatic solutions of 2x+2y=z in [1,n] by integer programming (HiGHS via scipy),
both ordered (x,y) and unordered {x<=y} counts."""
import sys
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix

def solve(n, ordered):
    sols = [(x, y, 2 * x + 2 * y) for x in range(1, n + 1) for y in range(x, n + 1) if 2 * x + 2 * y <= n]
    w = [(2 if (ordered and x != y) else 1) for (x, y, z) in sols]
    nv = n + len(sols)                       # c_1..c_n, m_t
    cost = np.zeros(nv); cost[n:] = w
    A = lil_matrix((2 * len(sols) + 1, nv)); lo = []; hi = []
    r = 0
    for t, (x, y, z) in enumerate(sols):
        vs = {}
        for v in (x, y, z):
            vs[v - 1] = vs.get(v - 1, 0) + 1
        # m >= c_x + c_y + c_z - 2   ->  m - sum c >= -2
        for k, cnt in vs.items(): A[r, k] = -cnt
        A[r, n + t] = 1; lo.append(-2); hi.append(np.inf); r += 1
        # m >= 1 - c_x - c_y - c_z   ->  m + sum c >= 1
        for k, cnt in vs.items(): A[r, k] = cnt
        A[r, n + t] = 1; lo.append(1); hi.append(np.inf); r += 1
    A[r, 0] = 1; lo.append(0); hi.append(0)   # symmetry: colour of 1 fixed
    res = milp(cost, constraints=LinearConstraint(A.tocsr(), lo, hi), integrality=np.ones(nv),
               bounds=Bounds(0, 1), options=dict(time_limit=600))
    return round(res.fun), res.status

for n in map(int, sys.argv[1:]):
    o = solve(n, True); u = solve(n, False)
    print(f"n={n}: ordered min {o[0]} (status {o[1]})   unordered min {u[0]} (status {u[1]})", flush=True)
