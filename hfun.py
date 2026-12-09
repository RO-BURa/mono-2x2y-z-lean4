"""First variation h for 2x+2y=z around the conjectured optimum.
F(g) = 1/8 + 1/4 [ A(G,G) + 2 B(G,g0) ],  G = g0+g1 on [0,1/2],
A(U,V) = iint_{s+t<=1/2} U(s)V(t),  B(U,v) = iint_{t>=2s} U(s) v(t)   (s in [0,1/2], t in [0,1]).
For a +-1 colouring g = g* - 2u (u = g* 1_sigma):  F - F* = int_sigma h + Q(u),
Q(u) = A(U,U) + 2 B(U,u0),  U = u0+u1,
h1(x) = -g1*(x) (a(x)+phi(x))            x in [0,1/2]
h0(x) = -g0*(x) (1[x<=1/2](a(x)+phi(x)) + psi(x)),
a(s) = int_0^{1/2-s} G*,  phi(s) = int_{2s}^1 g0*,  psi(t) = int_0^{min(t/2,1/2)} G*."""
from fractions import Fraction as F

H = F(1, 2)
B0 = [F(8, 77), F(38, 77)]      # g0*: -1 | +1 | -1
B1 = [F(10, 77)]                # g1*: -1 | +1   (on [0,1/2])
def g0(x):  return -1 if x < B0[0] else (1 if x < B0[1] else -1)
def g1(x):  return -1 if x < B1[0] else 1
def G(x):   return g0(x) + g1(x)

def integ(f, lo, hi, nodes):
    """exact integral of a step function f over [lo,hi] (nodes = its jump points)."""
    if hi <= lo: return F(0)
    pts = sorted({lo, hi} | {p for p in nodes if lo < p < hi})
    return sum(f((p + q) / 2) * (q - p) for p, q in zip(pts, pts[1:]))
NG = B0 + B1
def a(s):   return integ(G, F(0), H - s, NG)
def phi(s): return integ(g0, 2 * s, F(1), B0)
def psi(t): return integ(G, F(0), min(t / 2, H), NG)
def h1(x):  return -g1(x) * (a(x) + phi(x))
def h0(x):  return -g0(x) * ((a(x) + phi(x) if x <= H else 0) + psi(x))

# kinks of h: points where a, phi, psi or g change slope
def kinks():
    K0 = set(B0) | {H, F(1)}
    K1 = set(B1) | {H}
    for p in NG: K0.add(H - p); K1.add(H - p)          # a(s): s = 1/2 - node
    for p in B0: K0.add(p / 2); K1.add(p / 2)          # phi: 2s = node
    for p in NG: K0.add(2 * p)                         # psi: t/2 = node
    K0 = sorted(x for x in K0 if 0 <= x <= 1) ; K1 = sorted(x for x in K1 if 0 <= x <= H)
    return sorted(set([F(0)] + K0 + [F(1)])), sorted(set([F(0)] + K1 + [H]))

if __name__ == "__main__":
    K0, K1 = kinks()
    print("h0 nodes:")
    for x in K0:
        l = h0(x - F(1, 10**9)) if x > 0 else None; r = h0(x + F(1, 10**9)) if x < 1 else None
        print(f"  x={str(x):>8} ({float(x):.5f})  h0-={float(l) if l is not None else float('nan'):+.6f}  h0+={float(r) if r is not None else float('nan'):+.6f}")
    print("h1 nodes:")
    for x in K1:
        l = h1(x - F(1, 10**9)) if x > 0 else None; r = h1(x + F(1, 10**9)) if x < H else None
        print(f"  x={str(x):>8} ({float(x):.5f})  h1-={float(l) if l is not None else float('nan'):+.6f}  h1+={float(r) if r is not None else float('nan'):+.6f}")
