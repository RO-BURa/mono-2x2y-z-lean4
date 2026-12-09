"""Stage-3 preparation: re-derive the exported (Q, C) from a per-cell-pair 'sparse' formula that the Lean
proof will use, and check the bathtub constants with the exact piecewise-quadratic criterion of the Lean
lemma (decreasing clamp phi(s) = max 0 (min H (alpha - beta s)) on [a, b])."""
import sys, json, math
sys.path.insert(0, '.')
sys.set_int_max_str_digits(10 ** 7)
from fractions import Fraction as F
import verifyD
import gen_geom as gg
verifyD.NORM_BITS = 32
verifyD.GAMMA_BITS = 30
path = sys.argv[1]
A = verifyD.main(path, return_assembly=True)
Q, C, P, m, lens = A["Q"], A["C"], A["P"], A["m"], A["lens"]
cert = json.load(open(path))
THS = [F(x) for x in cert["THS"]]
NB = 32
def normalize(lst):
    zf = [max(0.0, float(x)) for x in lst]; t = sum(zf)
    if t == 0:
        zf = [1.0] + [0.0] * (len(zf) - 1); t = 1.0
    zf = [x / t for x in zf]
    k = max(range(len(zf)), key=lambda i: zf[i])
    D = 2 ** NB
    out = [F(math.floor(x * D), D) for x in zf]
    out[k] = 1 - (sum(out) - out[k])
    return out
GD = 2 ** 30
def rup(g):
    return F(-((-g.numerator * GD) // g.denominator), GD)
half = F(1, 2)
def cls(typ, c, d):
    if typ == "xy":
        if P[c + 1] + P[d + 1] <= half: return 1
        if P[c] + P[d] >= half: return 0
        return 2
    if 2 * P[c + 1] <= P[d]: return 1
    if 2 * P[c] >= P[d + 1]: return 0
    return 2
def area(typ, c, d):
    x0, x1, y0, y1 = P[c], P[c + 1], P[d], P[d + 1]
    if typ == "xy": hp = [(2, 2, 1)]
    else: hp = [(2, -1, 0), (-2, 1, 2)]
    from cont import rect_area
    return rect_area(x0, x1, y0, y1, hp)
pos = lambda z: z if z > 0 else F(0)
def quad_ok(lo, hi, A0, A1, A2):
    if hi < lo: return True
    q = lambda p: A0 + A1 * p + A2 * p * p
    if q(lo) < 0 or q(hi) < 0: return False
    return A2 <= 0 or 4 * A0 * A2 >= A1 * A1 or 2 * A2 * lo + A1 >= 0 or 2 * A2 * hi + A1 <= 0
def checkV(c1, c2, D, g):
    assert c2 <= c1 and D > 0
    K0 = pos(c1) ** 2 - pos(c2) ** 2
    K1 = pos(c1 - D) ** 2 - pos(c2 - D) ** 2
    b2, b1 = c2 / D, c1 / D
    cl = lambda z: min(F(1), max(F(0), z))
    ok1 = quad_ok(F(0), min(F(1), b2), -K0 - (c2 * c2 - c1 * c1), 4 * g * D + K0 - K1 - 2 * D * (c1 - c2), -4 * g * D)
    ok2 = quad_ok(max(F(0), b2), min(F(1), b1), -K0 + c1 * c1, 4 * g * D + K0 - K1 - 2 * c1 * D, -4 * g * D + D * D)
    ok3 = quad_ok(max(F(0), b1), F(1), -K0, 4 * g * D + K0 - K1, -4 * g * D)
    return ok1 and ok2 and ok3
def clamp_params(typ, side, c, d):
    x0, x1, y0, y1 = P[c], P[c + 1], P[d], P[d + 1]
    if typ == "xy":
        if side == "c": return (half - y0, F(1), y1 - y0, x0, x1)
        return (half - x0, F(1), x1 - x0, y0, y1)
    if side == "c": return (y1, F(2), y1 - y0, x0, x1)
    return (x1, half, x1 - x0, y0, y1)          # psi = H - phi2 (phi2 increasing)
# ---- per-type structure
TYPES = ["xy", "xz", "yz"]
WT = {"xy": [(0, 0), (0, 1), (1, 0), (1, 1)], "xz": [(0, 0), (1, 0)], "yz": [(0, 0), (1, 0)]}
cuts = {(e["typ"], e["c"], e["d"]): e for e in cert["cuts"]}
N = 2 * m
Qs = [[F(0)] * N for _ in range(N)]
Cs = F(0)
I = lambda r, cell: r * m + cell
nbad = 0
summ = {}
for typ in TYPES:
    pairs = WT[typ]
    rows = sorted(set(r for r, q in pairs)); cols = sorted(set(q for r, q in pairs))
    nr = {r: sum(1 for (rr, q) in pairs if rr == r) for r in rows}
    nq = {q: sum(1 for (r, qq) in pairs if qq == q) for q in cols}
    nR = len(pairs)
    for c in range(m):
        for d in range(m):
            k = cls(typ, c, d)
            ar = area(typ, c, d); full = lens[c] * lens[d]
            assert (k == 1) == (ar == full) and (k == 0) == (ar == 0), (typ, c, d)
            if k == 0: continue
            if k == 1:
                for (r, q) in pairs: Qs[I(r, c)][I(q, d)] += full / 4
                continue
            e = cuts[(typ, c, d)]
            rho = normalize(e["rho"]); kk = normalize(e["mk"])
            Dd = gg.cut_data([(2, 2, 1)] if typ == "xy" else [(2, -1, 0), (-2, 1, 2)], P[c], P[c + 1], P[d], P[d + 1])
            gc, gd, W, kb = rup(Dd["gc"]), rup(Dd["gd"]), Dd["W"], Dd["kb"]
            assert Dd["ar"] == ar and kb * full == ar
            # gamma checks with the Lean criterion
            for side, g in (("c", gc), ("d", gd)):
                al, be, H, a, b = clamp_params(typ, side, c, d)
                if not checkV(al - be * a, al - H - be * a, be * (b - a), g):
                    nbad += 1; print("gamma check FAILED", typ, c, d, side, float(g))
            kappa = rho[1] * full + rho[2] * ar
            const = -rho[0] * ar * nR - rho[1] * (full - ar) * nR
            lc, ec, ld, ed = {}, {}, {}, {}
            for r in rows:
                mu = normalize(e["ma"][str(r)])
                base = rho[2] * gc * lens[c]
                lc[r] = base * (mu[0] * nr[r] + sum(mu[j + 1] * THS[j] / 2 for j in range(len(THS)))) + rho[2] * W * full * kk[0] * nr[r]
                ec[r] = base * sum(mu[j + 1] / (2 * THS[j]) for j in range(len(THS)))
            for q in cols:
                mu = normalize(e["mb"][str(q)])
                base = rho[2] * gd * lens[d]
                ld[q] = base * (mu[0] * nq[q] + sum(mu[j + 1] * THS[j] / 2 for j in range(len(THS)))) + rho[2] * W * full * kk[1] * nq[q]
                ed[q] = base * sum(mu[j + 1] / (2 * THS[j]) for j in range(len(THS)))
            summ[(typ, c, d)] = (kappa, const, lc, ec, ld, ed)
            for (r, q) in pairs: Qs[I(r, c)][I(q, d)] += kappa / 4
            Cs += (const - sum(lc.values()) - sum(ld.values())) / 4
            for r in rows: Qs[I(r, c)][I(r, c)] += lc[r] / 4
            for q in cols: Qs[I(q, d)][I(q, d)] += ld[q] / 4
            for r in rows:      # - ec_r (sum_q wt(r,q) x_qd)^2
                qs = [q for (rr, q) in pairs if rr == r]
                for q1 in qs:
                    for q2 in qs: Qs[I(q1, d)][I(q2, d)] -= ec[r] / 4
            for q in cols:      # - ed_q (sum_r wt(r,q) x_rc)^2
                rs = [r for (r, qq) in pairs if qq == q]
                for r1 in rs:
                    for r2 in rs: Qs[I(r1, c)][I(r2, c)] -= ed[q] / 4
ok = all(Qs[i][j] + Qs[j][i] == 2 * Q[i, j] for i in range(N) for j in range(N))
print("sparse assembly: Q' + Q'^T == 2 Q :", ok, "; C' == C :", Cs == C, "; gamma failures:", nbad)
print("cut pairs:", len(summ), " cut entries in cert:", len(cuts))
