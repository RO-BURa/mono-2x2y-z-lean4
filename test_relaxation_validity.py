"""Adversarial test of the relaxation inequality behind the certificate:
      F(g) >= T + C + n^T Q n      (n = cell means of g)
for colourings g that are NOT constant on the SDP cells (the verifier's own self-test only uses
cell-constant ones).  F(g) is computed exactly on a fine grid.  Families:
  (1) g* with every breakpoint shifted by a random amount (deviation at cell ends = bathtub-extremal),
  (2) random cell-constant colourings with a random end-piece of many cells flipped,
  (3) fully random fine colourings."""
import sys, json, random
from fractions import Fraction as F
import numpy as np
import verifyD

A = verifyD.main(sys.argv[1], return_assembly=True)
E, P, m, K, N, Q, C, T = (A[k] for k in ("E", "P", "m", "K", "N", "Q", "C", "T"))
SUB = int(sys.argv[2]) if len(sys.argv) > 2 else 6
rnd = random.Random(7)

def fine_grid(extra):
    pts = set(P) | set(extra)
    for i in range(m):
        for k in range(1, SUB):
            pts.add(P[i] + (P[i + 1] - P[i]) * k / SUB)
    return sorted(pts)

def evaluate(funcs, extra):
    Pf = fine_grid(extra); mf = len(Pf) - 1
    vals = [[F(funcs[r]((Pf[i] + Pf[i + 1]) / 2)) for i in range(mf)] for r in range(K)]
    Fg = E.F_step_groups(Pf, vals)
    # cell means on the SDP grid
    n = []
    for r in range(K):
        for i in range(m):
            s = sum(vals[r][j] * (Pf[j + 1] - Pf[j]) for j in range(mf) if P[i] <= Pf[j] and Pf[j + 1] <= P[i + 1])
            n.append(s / (P[i + 1] - P[i]))
    bound = T + C + sum(Q[i, j] * n[i] * n[j] for i in range(N) for j in range(N) if Q[i, j] != 0)
    return Fg, bound

def step(signs, bps):
    return lambda x: signs[sum(1 for b in bps if b < x)]

worst = None
for trial in range(int(sys.argv[3]) if len(sys.argv) > 3 else 12):
    fam = trial % 3
    if fam == 0:      # shifted breakpoints of g*
        d = lambda: F(rnd.randint(-40, 40), 77 * 40)
        b0 = sorted([F(8, 77) + d(), F(38, 77) + d()]); b1 = [F(10, 77) + d()]
        funcs = [step([-1, 1, -1], b0), step([-1, 1], b1)]; extra = b0 + b1
    elif fam == 1:    # cell-constant random + flipped end pieces inside cells
        cs = [[rnd.choice([-1, 1]) for _ in range(m)] for r in range(K)]
        cut = {}
        for r in range(K):
            for i in range(m):
                fr = F(rnd.randint(1, 9), 10)
                cut[(r, i)] = (P[i] + (P[i + 1] - P[i]) * fr, rnd.random() < 0.5)
        def mk(r):
            def f(x):
                i = max(j for j in range(m) if P[j] <= x)
                i = min(i, m - 1)
                pt, left = cut[(r, i)]
                flip = (x < pt) if left else (x > pt)
                return -cs[r][i] if flip else cs[r][i]
            return f
        funcs = [mk(r) for r in range(K)]; extra = [cut[k][0] for k in cut]
    else:             # random fine colouring
        tab = {}
        def mk2(r):
            def f(x):
                key = (r, x)
                if key not in tab: tab[key] = rnd.choice([-1, 1])
                return tab[key]
            return f
        funcs = [mk2(r) for r in range(K)]; extra = []
    Fg, bd = evaluate(funcs, extra)
    gap = Fg - bd
    worst = gap if worst is None else min(worst, gap)
    print(f"trial {trial} family {fam}: F(g) = {float(Fg):.8f}  bound = {float(bd):.8f}  F-bound = {float(gap):+.3e}  {'OK' if gap >= 0 else 'VIOLATION'}", flush=True)
print("min slack:", float(worst), "->", "ALL OK" if worst >= 0 else "VIOLATION FOUND")
