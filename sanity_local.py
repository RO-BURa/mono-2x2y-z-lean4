"""Sanity check (not part of the proof): F(g) - 1/154 >= 0 for random breakpoint moves near g*,
including moves of the odd colouring near 1/2 and combined moves along the softest direction of M."""
import sys, random
sys.path.insert(0, ".")
from fractions import Fraction as F
from mono3 import EqC
E = EqC(2, 2, 1)
rnd = random.Random(3)
def Fval(b0, b1, top1):
    # g0: - | + | - with breakpoints b0 ; g1: - | + on [0, top1), then - on [top1, 1/2], free above 1/2
    pts = sorted(set([F(0), F(1), F(1, 2)] + b0 + b1 + [top1]))
    mid = [(p + q) / 2 for p, q in zip(pts, pts[1:])]
    v0 = [F(-1 if x < b0[0] else (1 if x < b0[1] else -1)) for x in mid]
    v1 = [F(-1 if x < b1[0] else (1 if x < top1 else -1)) for x in mid]
    return E.F_step_groups(pts, [v0, v1])
worst = None
for t in range(40):
    d = lambda: F(rnd.randint(-300, 300), 10000)
    b0 = [F(8, 77) + d(), F(38, 77) + d()]; b1 = [F(10, 77) + d()]
    top1 = F(1, 2) - abs(d()) * (t % 2)
    val = Fval(b0, b1, top1) - F(1, 154)
    worst = val if worst is None else min(worst, val)
print("min over 40 random local moves of F - 1/154 =", float(worst), "(>= 0 expected)")
