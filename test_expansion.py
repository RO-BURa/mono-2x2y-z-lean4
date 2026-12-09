"""Exact test of  F(g) = F* + int_sigma h + Q(u)  for random +-1 step colourings g (u = g* 1_sigma),
and of the closed form F = 1/8 + 1/4 [A(G,G) + 2 B(G,g0)] against the general tool (EqC)."""
import sys, random
sys.path.insert(0, ".")
from fractions import Fraction as F
from mono3 import EqC
from cont import rect_area
import hfun

E = EqC(2, 2, 1)
H = F(1, 2)
def A_area(x0, x1, y0, y1):   # region s + t <= 1/2
    return rect_area(x0, x1, y0, y1, [(1, 1, H)])
def B_area(x0, x1, y0, y1):   # region t >= 2s  <=>  2s - t <= 0
    return rect_area(x0, x1, y0, y1, [(2, -1, 0)])

def run(seed, den=154 * 3):
    rnd = random.Random(seed)
    P = [F(i, den) for i in range(den + 1)]
    P = sorted(set(P) | {F(8, 77), F(10, 77), F(38, 77), H})
    m = len(P) - 1
    mid = [(P[i] + P[i + 1]) / 2 for i in range(m)]
    gs0 = [F(hfun.g0(x)) for x in mid]; gs1 = [F(hfun.g1(x)) for x in mid]
    # random flip set: a few random intervals of cells
    fl0 = [0] * m; fl1 = [0] * m
    for _ in range(rnd.randint(1, 4)):
        i = rnd.randrange(m); j = min(m, i + rnd.randint(1, 30))
        for k in range(i, j): fl0[k] = 1
    for _ in range(rnd.randint(0, 3)):
        i = rnd.randrange(m); j = min(m, i + rnd.randint(1, 30))
        for k in range(i, j): fl1[k] = 1
    g0 = [gs0[i] * (1 - 2 * fl0[i]) for i in range(m)]
    g1 = [gs1[i] * (1 - 2 * fl1[i]) for i in range(m)]
    Fg = E.F_step_groups(P, [g0, g1])
    Fs = E.F_step_groups(P, [gs0, gs1])
    assert Fs == F(1, 154), Fs
    # closed form
    lens = [P[i + 1] - P[i] for i in range(m)]
    half = [i for i in range(m) if P[i + 1] <= H]
    G = {i: g0[i] + g1[i] for i in half}
    A = sum(G[i] * G[j] * A_area(P[i], P[i + 1], P[j], P[j + 1]) for i in half for j in half)
    B = sum(G[i] * g0[j] * B_area(P[i], P[i + 1], P[j], P[j + 1]) for i in half for j in range(m))
    assert Fg == F(1, 8) + (A + 2 * B) / 4, "closed form mismatch"
    # expansion: int_sigma h (h piecewise linear -> exact Simpson on each cell is exact for PL with
    # kinks only at grid nodes; all kinks of h are grid nodes here) + Q(u)
    def cell_int(hf, i):
        a_, b_ = P[i], P[i + 1]
        return (hf(a_) + 4 * hf((a_ + b_) / 2) + hf(b_)) * (b_ - a_) / 6
    lin = sum(cell_int(hfun.h0, i) for i in range(m) if fl0[i]) + \
          sum(cell_int(hfun.h1, i) for i in half if fl1[i])
    u0 = [gs0[i] * fl0[i] for i in range(m)]; u1 = [gs1[i] * fl1[i] for i in range(m)]
    U = {i: u0[i] + u1[i] for i in half}
    QA = sum(U[i] * U[j] * A_area(P[i], P[i + 1], P[j], P[j + 1]) for i in half for j in half)
    QB = sum(U[i] * u0[j] * B_area(P[i], P[i + 1], P[j], P[j + 1]) for i in half for j in range(m))
    Q = QA + 2 * QB
    ok = (Fg - Fs == lin + Q)
    return ok, float(Fg - Fs), float(lin), float(Q)

K0, K1 = hfun.kinks()
assert all((x * 462).denominator == 1 for x in K0 + K1), "kinks must lie on the test grid"
for s in range(6):
    print(run(s))
