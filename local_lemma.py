#!/usr/bin/env python3
"""LOCAL LEMMA for 2x+2y=z (exact rational verification).

Setting.  g = (g0 on [0,1], g1 on [0,1/2]) +-1 valued (group 1 on (1/2,1] never matters).
g* = optimal colouring (breakpoints 8/77, 38/77 for g0; 10/77 for g1), sigma = {g != g*},
u = g* 1_sigma, U = (u0+u1)|[0,1/2].  Exact identity (tested in test_expansion.py):
      F(g) - 1/154 = E(sigma) := int_sigma h + Q(u),   Q(u) = A(U,U) + 2 B(U,u0),
A(f,g) = iint_{s+t<=1/2} f(s)g(t),  B(f,g) = iint_{t>=2s} f(s)g(t)   (kernels take values in {0,1}).

Claim.  If |sigma| <= r := h_far/6 then E(sigma) >= 0.

Proof.  Zones Z_a=(g0, 8/77), Z_b=(g1, 10/77), Z_c=(g0, 38/77), Z_d=(g1, 1/2^-) (radii below);
sigma_N = sigma in zones (mass m_N), sigma_F = rest (mass m_F).
 (1) h >= h_far on the far region                                   [checked]
 (2) h(beta +- y) >= kappa y on each zone side  => int_{sigma in Z_beta} h >= kappa/2 (mL^2+mR^2)
     >= kappa/2 U_beta^2  (bathtub; U_beta = int_{Z_beta} u = +-(mL-mR) since g* flips at beta)
 (3) every kernel is constant on every zone x zone block               [checked]
     => Q(u_N) = (U_a+U_b)^2 + 2 (U_a+U_b) U_c                       [block values printed]
 (4) M = [[ka/2+1,1,1],[1,kb/2+1,1],[1,1,kc/2]] is positive definite   [checked]
     => int_{sigma_N} h + Q(u_N) >= U^T M U >= 0
 (5) |kernels| <= 1 gives |Q(u) - Q(u_N)| <= 6 m_N m_F + 3 m_F^2, so
     E >= U^T M U + m_F (h_far - 6 m_N - 3 m_F) >= m_F (h_far - 6 |sigma|) >= 0.            QED
"""
from fractions import Fraction as F
import hfun

H = F(1, 2)
D = F(1, 231)
ZONES = {   # name: (group, centre, rho_left, rho_right, sign of g* on the left)
    "a": (0, F(8, 77), 8 * D, 8 * D, -1),
    "b": (1, F(10, 77), 12 * D, 12 * D, -1),
    "c": (0, F(38, 77), 10 * D, 34 * D, +1),
    "d": (1, H, 12 * D, F(0), +1),
}
hf = {0: hfun.h0, 1: hfun.h1}
dom = {0: (F(0), F(1)), 1: (F(0), H)}
K0, K1 = hfun.kinks()
kinks = {0: K0, 1: K1}

def zone_iv(z):
    g, c, l, r, _ = ZONES[z]; return g, c - l, c + r

def main():
    ok = True
    # zones inside the domain and disjoint
    for z in ZONES:
        g, lo, hi = zone_iv(z)
        assert dom[g][0] <= lo and hi <= dom[g][1], z
    for z1 in ZONES:
        for z2 in ZONES:
            if z1 < z2 and ZONES[z1][0] == ZONES[z2][0]:
                _, l1, h1_ = zone_iv(z1); _, l2, h2 = zone_iv(z2)
                assert h1_ < l2 or h2 < l1, (z1, z2)
    # (1) far-region minimum of h (h is piecewise linear with known kinks -> check kinks and zone ends)
    hfar = None
    for g in (0, 1):
        zs = sorted(zone_iv(z)[1:] for z in ZONES if ZONES[z][0] == g)
        # far region of group g = closure of dom minus open zones = list of closed intervals
        far, cur = [], dom[g][0]
        for (lo, hi) in zs:
            if cur < lo: far.append((cur, lo))
            cur = max(cur, hi)
        if cur < dom[g][1]: far.append((cur, dom[g][1]))
        for (lo, hi) in far:
            pts = [lo, hi] + [x for x in kinks[g] if lo < x < hi]
            mn = min(hf[g](x) for x in pts)
            hfar = mn if hfar is None else min(hfar, mn)
        print(f"    group {g} far intervals: " + ", ".join(f"[{float(l):.4f},{float(h):.4f}]" for l, h in far))
    print(f"(1) h_far = {hfar} = {float(hfar):.6f}")
    # (2) kappa per zone side: min over y in (0, rho] of h(beta +- y)/y ; on each linear piece h/y is
    #     monotone, so the min is at a kink inside the zone or at the zone end
    kap = {}
    for z, (g, c, rl, rr, s) in ZONES.items():
        assert hf[g](c) == 0
        ks = []
        for (sgn, rho) in ((-1, rl), (1, rr)):
            if rho == 0: continue
            cand = [rho] + [abs(x - c) for x in kinks[g] if 0 < (x - c) * sgn <= rho]
            ks.append(min(hf[g](c + sgn * y) / y for y in cand))
        kap[z] = min(ks)
        print(f"(2) zone {z}: [{float(c - rl):.4f},{float(c + rr):.4f}] kappa = {kap[z]} = {float(kap[z]):.4f}")
    # (3) block constancy.  A-kernel: s,t in [0,1/2], line s+t=1/2 ; B-kernel: s in [0,1/2] (any group),
    #     t group 0, line t = 2s.  A block is fine if the linear form has one sign on all 4 corners.
    def clip_half(lo, hi):
        return (lo, min(hi, H)) if lo < H else None
    def const_val(fun, ivs, ivt):
        vals = [fun(s, t) for s in ivs for t in ivt]
        if all(v >= 0 for v in vals): return 1
        if all(v <= 0 for v in vals): return 0
        return None
    blockA, blockB = {}, {}
    for z1 in ZONES:
        for z2 in ZONES:
            g1_, l1, h1_ = zone_iv(z1); g2, l2, h2 = zone_iv(z2)
            i1, i2 = clip_half(l1, h1_), clip_half(l2, h2)
            if i1 and i2:
                v = const_val(lambda s, t: H - s - t, i1, i2)       # 1 iff s+t <= 1/2
                if v is None: print("   A-block not constant:", z1, z2); ok = False
                blockA[(z1, z2)] = v
            if i1 and g2 == 0:
                v = const_val(lambda s, t: t - 2 * s, i1, (l2, h2))  # 1 iff t >= 2s
                if v is None: print("   B-block not constant:", z1, z2); ok = False
                blockB[(z1, z2)] = v
    print("(3) A-kernel blocks equal to 1:", sorted(k for k, v in blockA.items() if v == 1))
    print("    B-kernel blocks equal to 1:", sorted(k for k, v in blockB.items() if v == 1))
    expectA = {("a", "a"), ("a", "b"), ("b", "a"), ("b", "b")}
    expectB = {("a", "c"), ("b", "c")}
    assert {k for k, v in blockA.items() if v == 1} == expectA
    assert {k for k, v in blockB.items() if v == 1} == expectB
    # (4) M positive definite (leading principal minors, exact)
    M = [[kap["a"] / 2 + 1, F(1), F(1)], [F(1), kap["b"] / 2 + 1, F(1)], [F(1), F(1), kap["c"] / 2]]
    m1 = M[0][0]; m2 = M[0][0] * M[1][1] - M[0][1] * M[1][0]
    m3 = (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1]) - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
          + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))
    print(f"(4) M minors: {float(m1):.4f}, {float(m2):.4f}, {float(m3):.4f}  -> PD: {m1 > 0 and m2 > 0 and m3 > 0}")
    ok = ok and m1 > 0 and m2 > 0 and m3 > 0 and hfar > 0
    r = hfar / 6
    print(f"(5) radius r = h_far/6 = {r} = {float(r):.6f}")
    print("LOCAL LEMMA VERIFIED" if ok else "FAILED")
    return r if ok else None

if __name__ == "__main__":
    main()
