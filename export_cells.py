"""Export the per-cut-pair data of the far-region certificate (normalised multipliers, rounded bathtub
constants) as Lean data, and re-check in exact arithmetic that the Lean-side formulas (closed-form
areas, coefficient formulas) reproduce the exported (Q, C) of Far221/Data.lean."""
import sys, json, math
sys.path.insert(0, '.')
sys.set_int_max_str_digits(10 ** 7)
from fractions import Fraction as F
import verifyD
import gen_geom as gg
from cont import rect_area
verifyD.NORM_BITS = 32
verifyD.GAMMA_BITS = 30
path, out = sys.argv[1], sys.argv[2]
A = verifyD.main(path, return_assembly=True)
Q, C, P, m, lens = A["Q"], A["C"], A["P"], A["m"], A["lens"]
cert = json.load(open(path))
THS = [F(x) for x in cert["THS"]]
assert THS == [F(1, 100), F(3, 100), F(1, 10), F(3, 10), F(1)]
def normalize(lst):
    zf = [max(0.0, float(x)) for x in lst]; t = sum(zf)
    if t == 0:
        zf = [1.0] + [0.0] * (len(zf) - 1); t = 1.0
    zf = [x / t for x in zf]
    k = max(range(len(zf)), key=lambda i: zf[i])
    D = 2 ** 32
    o = [F(math.floor(x * D), D) for x in zf]
    o[k] = 1 - (sum(o) - o[k])
    return o
GD = 2 ** 30
rup = lambda g: F(-((-g.numerator * GD) // g.denominator), GD)
half = F(1, 2)
pos = lambda z: z if z > 0 else F(0)
TY = ["xy", "xz", "yz"]
def cls(t, c, d):
    if t == 0:
        if P[c + 1] + P[d + 1] <= half: return 1
        if P[c] + P[d] >= half: return 0
        return 2
    if 2 * P[c + 1] <= P[d]: return 1
    if 2 * P[c] >= P[d + 1]: return 0
    return 2
def clampC(t, c, d):      # c-side clamp (alpha, beta, H) on [P_c, P_{c+1}]
    if t == 0: return (half - P[d], F(1), P[d + 1] - P[d])
    return (P[d + 1], F(2), P[d + 1] - P[d])
def clampD(t, c, d):      # d-side (decreasing) clamp on [P_d, P_{d+1}]
    if t == 0: return (half - P[c], F(1), P[c + 1] - P[c])
    return (P[c + 1], half, P[c + 1] - P[c])
def arQ(t, c, d):
    al, be, H = clampC(t, c, d); a, b = P[c], P[c + 1]
    return (pos(al - be * a) ** 2 - pos(al - be * b) ** 2 - pos(al - H - be * a) ** 2 + pos(al - H - be * b) ** 2) / (2 * be)
cuts = {(e["typ"], e["c"], e["d"]): e for e in cert["cuts"]}
rows = []
for t in range(3):
    for c in range(m):
        for d in range(m):
            k = cls(t, c, d)
            hp = [(2, 2, 1)] if t == 0 else [(2, -1, 0), (-2, 1, 2)]
            ar = rect_area(P[c], P[c + 1], P[d], P[d + 1], hp)
            full = lens[c] * lens[d]
            assert (k == 1) == (ar == full) and (k == 0) == (ar == 0)
            if k == 2:
                assert arQ(t, c, d) == ar, ("area formula", t, c, d)
                e = cuts[(TY[t], c, d)]
                Dd = gg.cut_data(hp, P[c], P[c + 1], P[d], P[d + 1])
                ent = dict(t=t, c=c, d=d, rho=normalize(e["rho"]), ma0=normalize(e["ma"]["0"]),
                           ma1=normalize(e["ma"]["1"]), mb0=normalize(e["mb"]["0"]),
                           mb1=normalize(e["mb"]["1"]) if t == 0 else [], kk=normalize(e["mk"]),
                           gc=rup(Dd["gc"]), gd=rup(Dd["gd"]), W=Dd["W"])
                assert (t == 0) == ("1" in e["mb"])
                rows.append(ent)
assert len(rows) == len(cuts) == 156
# ---- Lean-side coefficient formulas, re-assembled
def Sth(mu): return sum(mu[j + 1] * THS[j] / 2 for j in range(5))
def Sinv(mu): return sum(mu[j + 1] / (2 * THS[j]) for j in range(5))
lookup = {(r["t"], r["c"], r["d"]): r for r in rows}
def coeffs(t, c, d):
    """(cross, const, lc0, lc1, ecS, ld0, ld1, edS) of the per-pair lower bound"""
    k = cls(t, c, d); full = lens[c] * lens[d]
    if k == 0: return (F(0),) * 8
    if k == 1: return (full,) + (F(0),) * 7
    r = lookup[(t, c, d)]; ar = arQ(t, c, d)
    r0, r1, r3 = r["rho"]; k0, k1 = r["kk"]
    nR = 4 if t == 0 else 2; nr = 2 if t == 0 else 1; nq0 = 2; nq1 = 2 if t == 0 else 0
    bc = r3 * r["gc"] * lens[c]; bd = r3 * r["gd"] * lens[d]
    lc0 = bc * (r["ma0"][0] * nr + Sth(r["ma0"])) + r3 * r["W"] * full * k0 * nr
    lc1 = bc * (r["ma1"][0] * nr + Sth(r["ma1"])) + r3 * r["W"] * full * k0 * nr
    ecS = bc * (Sinv(r["ma0"]) + Sinv(r["ma1"]))
    ld0 = bd * (r["mb0"][0] * nq0 + Sth(r["mb0"])) + r3 * r["W"] * full * k1 * nq0
    ld1 = (bd * (r["mb1"][0] * nq1 + Sth(r["mb1"])) + r3 * r["W"] * full * k1 * nq1) if t == 0 else F(0)
    edS = bd * (Sinv(r["mb0"]) + (Sinv(r["mb1"]) if t == 0 else 0))
    const = -r0 * ar * nR - r1 * (full - ar) * nR
    return (r1 * full + r3 * ar, const, lc0, lc1, ecS, ld0, ld1, edS)
CO = {(t, c, d): coeffs(t, c, d) for t in range(3) for c in range(m) for d in range(m)}
inQ = lambda t, q: 1 if (t == 0 or q == 0) else 0
def Qp(i, j):
    r1, e1, r2, e2 = i // m, i % m, j // m, j % m
    s = F(0)
    for t in range(3):
        s += CO[(t, e1, e2)][0] * inQ(t, r2)
        if e1 == e2:
            for d in range(m):
                co = CO[(t, e1, d)]
                s += (co[2 + r1] if r1 == r2 else 0) - co[7]
            for c in range(m):
                co = CO[(t, c, e1)]
                s += (co[5 + r1] if r1 == r2 else 0) - co[4] * inQ(t, r1) * inQ(t, r2)
    return s / 4
N = 2 * m
ok = all(Qp(i, j) + Qp(j, i) == 2 * Q[i, j] for i in range(N) for j in range(N))
Cp = sum(co[1] - co[2] - co[3] - co[5] - co[6] for co in CO.values()) / 4
print("Lean-side formulas: Q' + Q'^T == 2Q:", ok, "; C' == C:", Cp == C)
assert ok and Cp == C
# ---- write Lean data
def rat(x):
    x = F(x); return f"({x.numerator}/{x.denominator} : ℚ)" if x.denominator != 1 else f"({x.numerator} : ℚ)"
def lst(v): return "[" + ", ".join(rat(x) for x in v) + "]"
L = ["/- AUTO-GENERATED by stage3/export_cells.py: per-cut-pair data of the far-region certificate",
     "   (normalised multipliers ρ, μ, κ-weights and bathtub constants rounded up to 2^-30). -/",
     "import Far221.CellTools\n", "namespace L221\n", "set_option maxRecDepth 100000\n",
     "structure CutE where\n  r0 : ℚ\n  r1 : ℚ\n  r3 : ℚ\n  ma0 : List ℚ\n  ma1 : List ℚ\n  mb0 : List ℚ\n  mb1 : List ℚ\n  k0 : ℚ\n  k1 : ℚ\n  gc : ℚ\n  gd : ℚ\n  W : ℚ\n",
     "/-- (type, c, d, data); type 0 = xy (s+t ≤ 1/2), 1 = xz, 2 = yz (2s < t) -/"]
L.append("def cutList : List (ℕ × ℕ × ℕ × CutE) := [")
items = []
for r in rows:
    items.append(f"  ({r['t']}, {r['c']}, {r['d']}, ⟨{rat(r['rho'][0])}, {rat(r['rho'][1])}, {rat(r['rho'][2])}, "
                 f"{lst(r['ma0'])}, {lst(r['ma1'])}, {lst(r['mb0'])}, {lst(r['mb1'])}, {rat(r['kk'][0])}, {rat(r['kk'][1])}, "
                 f"{rat(r['gc'])}, {rat(r['gd'])}, {rat(r['W'])}⟩)")
L.append(",\n".join(items) + "]\n")
L.append("end L221\n")
open(out, "w").write("\n".join(L))
print("wrote", out, "with", len(rows), "cut entries")
