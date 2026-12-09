/-
  Far221.CellAlg — the algebra of the per-pair inequalities B1 / B3 (stage 3).
  Pure real-number lemmas: given the analytic facts about one cut pair of cells, the sum of its
  pair integrals is at least the quadratic lower bound used by the certificate.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section

namespace L221

/-- a probability vector over {|a| ≤ n} ∪ five AM-GM thresholds θ = 1/100, 3/100, 1/10, 3/10, 1 -/
structure MuR where
  m0 : ℝ
  m1 : ℝ
  m2 : ℝ
  m3 : ℝ
  m4 : ℝ
  m5 : ℝ

def MuR.ok (μ : MuR) : Prop :=
  0 ≤ μ.m0 ∧ 0 ≤ μ.m1 ∧ 0 ≤ μ.m2 ∧ 0 ≤ μ.m3 ∧ 0 ≤ μ.m4 ∧ 0 ≤ μ.m5 ∧
    μ.m0 + μ.m1 + μ.m2 + μ.m3 + μ.m4 + μ.m5 = 1

def MuR.sth (μ : MuR) : ℝ :=
  μ.m1 * (1/100) / 2 + μ.m2 * (3/100) / 2 + μ.m3 * (1/10) / 2 + μ.m4 * (3/10) / 2 + μ.m5 * 1 / 2

def MuR.sinv (μ : MuR) : ℝ :=
  μ.m1 / (2 * (1/100)) + μ.m2 / (2 * (3/100)) + μ.m3 / (2 * (1/10)) + μ.m4 / (2 * (3/10))
    + μ.m5 / (2 * 1)

lemma amgm_t {a t θ : ℝ} (hθ : 0 < θ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |a| * t ≤ a ^ 2 / (2 * θ) + θ * t / 2 := by
  have ht2 : t ^ 2 ≤ t := by nlinarith
  have h1 : 2 * θ * |a| * t - θ ^ 2 * t ≤ a ^ 2 := by
    nlinarith [sq_nonneg (|a| - θ * t), sq_abs a, mul_le_mul_of_nonneg_left ht2 (sq_nonneg θ)]
  have h2 : |a| * t - θ * t / 2 ≤ a ^ 2 / (2 * θ) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [h1]
  linarith

lemma mu_bound {μ : MuR} (hμ : μ.ok) {a n t : ℝ} (ha : |a| ≤ n) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |a| * t ≤ (μ.m0 * n + μ.sth) * t + μ.sinv * a ^ 2 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, hs⟩ := hμ
  have e1 := mul_le_mul_of_nonneg_left (amgm_t (a := a) (θ := 1/100) (by norm_num) ht0 ht1) h1
  have e2 := mul_le_mul_of_nonneg_left (amgm_t (a := a) (θ := 3/100) (by norm_num) ht0 ht1) h2
  have e3 := mul_le_mul_of_nonneg_left (amgm_t (a := a) (θ := 1/10) (by norm_num) ht0 ht1) h3
  have e4 := mul_le_mul_of_nonneg_left (amgm_t (a := a) (θ := 3/10) (by norm_num) ht0 ht1) h4
  have e5 := mul_le_mul_of_nonneg_left (amgm_t (a := a) (θ := 1) (by norm_num) ht0 ht1) h5
  have e0 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha ht0) h0
  have hsum : (μ.m0 + μ.m1 + μ.m2 + μ.m3 + μ.m4 + μ.m5) * (|a| * t) = |a| * t := by
    rw [hs, one_mul]
  unfold MuR.sth MuR.sinv
  ring_nf at e0 e1 e2 e3 e4 e5 hsum ⊢
  linarith [e0, e1, e2, e3, e4, e5, hsum]

lemma side_bound {μ : MuR} (hμ : μ.ok) {a n t E G : ℝ} (ha : |a| ≤ n) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hG : 0 ≤ G) (hE : |E| ≤ G * t) :
    -(G * ((μ.m0 * n + μ.sth) * t + μ.sinv * a ^ 2)) ≤ a * E := by
  have h1 : -(|a| * (G * t)) ≤ a * E := by
    have := mul_le_mul_of_nonneg_left hE (abs_nonneg a)
    have h := neg_abs_le (a * E)
    rw [abs_mul] at h
    linarith
  have h2 := mul_le_mul_of_nonneg_left (mu_bound hμ ha ht0 ht1) hG
  nlinarith [h1, h2]

lemma cross_bound {Z L X Y W k0 k1 : ℝ} (hL : 0 ≤ L) (hX : |X| ≤ 1) (hY : |Y| ≤ 1) (hW : 1/2 ≤ W)
    (hk0 : 0 ≤ k0) (hk1 : 0 ≤ k1) (hk : k0 + k1 = 1)
    (hZ : |Z| ≤ 1/2 * ((L1 * (1 - X ^ 2)) * (L2 * (1 - Y ^ 2)))) (hL12 : L = L1 * L2)
    (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2) :
    -(W * L * (k0 * (1 - X ^ 2) + k1 * (1 - Y ^ 2))) ≤ Z := by
  have hs0 : 0 ≤ 1 - X ^ 2 := by nlinarith [abs_le.mp hX, sq_abs X]
  have hs1 : 1 - X ^ 2 ≤ 1 := by nlinarith [sq_nonneg X]
  have hu0 : 0 ≤ 1 - Y ^ 2 := by nlinarith [abs_le.mp hY, sq_abs Y]
  have hu1 : 1 - Y ^ 2 ≤ 1 := by nlinarith [sq_nonneg Y]
  set s := 1 - X ^ 2
  set u := 1 - Y ^ 2
  have hsu : s * u ≤ k0 * s + k1 * u := by
    have a1 : s * u ≤ s := by nlinarith
    have a2 : s * u ≤ u := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left a1 hk0, mul_le_mul_of_nonneg_left a2 hk1]
  have hZ' : |Z| ≤ 1/2 * (L * (s * u)) := by rw [hL12]; linarith [hZ]
  have hLsu : 0 ≤ L * (s * u) := mul_nonneg hL (mul_nonneg hs0 hu0)
  have h3 : 1/2 * (L * (s * u)) ≤ W * (L * (k0 * s + k1 * u)) := by
    have := mul_le_mul_of_nonneg_left hsu hL
    nlinarith [mul_le_mul_of_nonneg_right hW hLsu]
  have := neg_abs_le Z
  nlinarith

set_option maxHeartbeats 1000000 in
/-- type xy: the four pairs (r, q) ∈ {0,1}² -/
theorem alg_xy {X Y E F : ℕ → ℝ} {J Z : ℕ → ℕ → ℝ} {ar lc ld gc gd W r0 r1 r3 k0 k1 : ℝ}
    {ma0 ma1 mb0 mb1 : MuR}
    (hX : ∀ r < 2, |X r| ≤ 1) (hY : ∀ q < 2, |Y q| ≤ 1) (hlc : 0 ≤ lc) (hld : 0 ≤ ld)
    (hgc : 0 ≤ gc) (hgd : 0 ≤ gd) (hW : 1/2 ≤ W)
    (hr0 : 0 ≤ r0) (hr1 : 0 ≤ r1) (hr3 : 0 ≤ r3) (hr : r0 + r1 + r3 = 1)
    (hk0 : 0 ≤ k0) (hk1 : 0 ≤ k1) (hk : k0 + k1 = 1)
    (hma0 : ma0.ok) (hma1 : ma1.ok) (hmb0 : mb0.ok) (hmb1 : mb1.ok)
    (hJ : ∀ r < 2, ∀ q < 2, J r q = X r * Y q * ar + X r * F q + Y q * E r + Z r q)
    (hJa : ∀ r < 2, ∀ q < 2, -ar ≤ J r q)
    (hJb : ∀ r < 2, ∀ q < 2, lc * ld * X r * Y q - (lc * ld - ar) ≤ J r q)
    (hE : ∀ r < 2, |E r| ≤ gc * lc * (1 - X r ^ 2))
    (hF : ∀ q < 2, |F q| ≤ gd * ld * (1 - Y q ^ 2))
    (hZ : ∀ r < 2, ∀ q < 2, |Z r q| ≤ 1/2 * ((lc * (1 - X r ^ 2)) * (ld * (1 - Y q ^ 2)))) :
    (r1 * (lc * ld) + r3 * ar) * ((X 0 + X 1) * (Y 0 + Y 1))
      + (-r0 * ar * 4 - r1 * (lc * ld - ar) * 4)
      - (r3 * gc * lc * (ma0.m0 * 2 + ma0.sth) + r3 * W * (lc * ld) * k0 * 2) * (1 - X 0 ^ 2)
      - (r3 * gc * lc * (ma1.m0 * 2 + ma1.sth) + r3 * W * (lc * ld) * k0 * 2) * (1 - X 1 ^ 2)
      - r3 * gc * lc * (ma0.sinv + ma1.sinv) * (Y 0 + Y 1) ^ 2
      - (r3 * gd * ld * (mb0.m0 * 2 + mb0.sth) + r3 * W * (lc * ld) * k1 * 2) * (1 - Y 0 ^ 2)
      - (r3 * gd * ld * (mb1.m0 * 2 + mb1.sth) + r3 * W * (lc * ld) * k1 * 2) * (1 - Y 1 ^ 2)
      - r3 * gd * ld * (mb0.sinv + mb1.sinv) * (X 0 + X 1) ^ 2
    ≤ J 0 0 + J 0 1 + J 1 0 + J 1 1 := by
  have hX0 := hX 0 (by norm_num); have hX1 := hX 1 (by norm_num)
  have hY0 := hY 0 (by norm_num); have hY1 := hY 1 (by norm_num)
  have t0 : ∀ r < 2, 0 ≤ 1 - X r ^ 2 := fun r hr => by nlinarith [abs_le.mp (hX r hr), sq_abs (X r)]
  have t1 : ∀ r < 2, 1 - X r ^ 2 ≤ 1 := fun r _ => by nlinarith [sq_nonneg (X r)]
  have u0 : ∀ q < 2, 0 ≤ 1 - Y q ^ 2 := fun q hq => by nlinarith [abs_le.mp (hY q hq), sq_abs (Y q)]
  have u1 : ∀ q < 2, 1 - Y q ^ 2 ≤ 1 := fun q _ => by nlinarith [sq_nonneg (Y q)]
  have hYs : |Y 0 + Y 1| ≤ 2 := (abs_add_le _ _).trans (by linarith)
  have hXs : |X 0 + X 1| ≤ 2 := (abs_add_le _ _).trans (by linarith)
  have hG1 : 0 ≤ gc * lc := mul_nonneg hgc hlc
  have hG2 : 0 ≤ gd * ld := mul_nonneg hgd hld
  -- c-side bathtub terms
  have sE0 := side_bound hma0 hYs (t0 0 (by norm_num)) (t1 0 (by norm_num)) hG1 (hE 0 (by norm_num))
  have sE1 := side_bound hma1 hYs (t0 1 (by norm_num)) (t1 1 (by norm_num)) hG1 (hE 1 (by norm_num))
  -- d-side
  have sF0 := side_bound hmb0 hXs (u0 0 (by norm_num)) (u1 0 (by norm_num)) hG2 (hF 0 (by norm_num))
  have sF1 := side_bound hmb1 hXs (u0 1 (by norm_num)) (u1 1 (by norm_num)) hG2 (hF 1 (by norm_num))
  -- cross terms
  have cz : ∀ r < 2, ∀ q < 2, -(W * (lc * ld) * (k0 * (1 - X r ^ 2) + k1 * (1 - Y q ^ 2))) ≤ Z r q :=
    fun r hr q hq => cross_bound (mul_nonneg hlc hld) (hX r hr) (hY q hq) hW hk0 hk1 hk (hZ r hr q hq)
      rfl hlc hld
  have z00 := cz 0 (by norm_num) 0 (by norm_num); have z01 := cz 0 (by norm_num) 1 (by norm_num)
  have z10 := cz 1 (by norm_num) 0 (by norm_num); have z11 := cz 1 (by norm_num) 1 (by norm_num)
  -- the B3 lower bound for the sum
  set S := J 0 0 + J 0 1 + J 1 0 + J 1 1 with hSdef
  have hS : S = ar * ((X 0 + X 1) * (Y 0 + Y 1)) + ((Y 0 + Y 1) * E 0 + (Y 0 + Y 1) * E 1)
      + ((X 0 + X 1) * F 0 + (X 0 + X 1) * F 1) + (Z 0 0 + Z 0 1 + Z 1 0 + Z 1 1) := by
    rw [hSdef, hJ 0 (by norm_num) 0 (by norm_num), hJ 0 (by norm_num) 1 (by norm_num),
      hJ 1 (by norm_num) 0 (by norm_num), hJ 1 (by norm_num) 1 (by norm_num)]
    ring
  set L3 := ar * ((X 0 + X 1) * (Y 0 + Y 1))
      - gc * lc * ((ma0.m0 * 2 + ma0.sth) * (1 - X 0 ^ 2) + ma0.sinv * (Y 0 + Y 1) ^ 2)
      - gc * lc * ((ma1.m0 * 2 + ma1.sth) * (1 - X 1 ^ 2) + ma1.sinv * (Y 0 + Y 1) ^ 2)
      - gd * ld * ((mb0.m0 * 2 + mb0.sth) * (1 - Y 0 ^ 2) + mb0.sinv * (X 0 + X 1) ^ 2)
      - gd * ld * ((mb1.m0 * 2 + mb1.sth) * (1 - Y 1 ^ 2) + mb1.sinv * (X 0 + X 1) ^ 2)
      - W * (lc * ld) * (k0 * (1 - X 0 ^ 2) + k1 * (1 - Y 0 ^ 2))
      - W * (lc * ld) * (k0 * (1 - X 0 ^ 2) + k1 * (1 - Y 1 ^ 2))
      - W * (lc * ld) * (k0 * (1 - X 1 ^ 2) + k1 * (1 - Y 0 ^ 2))
      - W * (lc * ld) * (k0 * (1 - X 1 ^ 2) + k1 * (1 - Y 1 ^ 2)) with hL3
  have hB3 : L3 ≤ S := by rw [hS, hL3]; linarith
  have hB0 : -ar * 4 ≤ S := by
    have := hJa 0 (by norm_num) 0 (by norm_num); have := hJa 0 (by norm_num) 1 (by norm_num)
    have := hJa 1 (by norm_num) 0 (by norm_num); have := hJa 1 (by norm_num) 1 (by norm_num)
    linarith
  have hB1 : lc * ld * ((X 0 + X 1) * (Y 0 + Y 1)) - (lc * ld - ar) * 4 ≤ S := by
    have := hJb 0 (by norm_num) 0 (by norm_num); have := hJb 0 (by norm_num) 1 (by norm_num)
    have := hJb 1 (by norm_num) 0 (by norm_num); have := hJb 1 (by norm_num) 1 (by norm_num)
    linarith
  have m0 := mul_le_mul_of_nonneg_left hB0 hr0
  have m1 := mul_le_mul_of_nonneg_left hB1 hr1
  have m3 := mul_le_mul_of_nonneg_left hB3 hr3
  have hSS : r0 * S + r1 * S + r3 * S = S := by rw [← add_mul, ← add_mul, hr, one_mul]
  rw [hL3] at m3
  linarith [m0, m1, m3, hSS]

set_option maxHeartbeats 1000000 in
/-- types xz, yz: the two pairs (r, 0), r ∈ {0,1} -/
theorem alg_xz {X E J Z : ℕ → ℝ} {Y0 F0 ar lc ld gc gd W r0 r1 r3 k0 k1 : ℝ}
    {ma0 ma1 mb0 : MuR}
    (hX : ∀ r < 2, |X r| ≤ 1) (hY : |Y0| ≤ 1) (hlc : 0 ≤ lc) (hld : 0 ≤ ld)
    (hgc : 0 ≤ gc) (hgd : 0 ≤ gd) (hW : 1/2 ≤ W)
    (hr0 : 0 ≤ r0) (hr1 : 0 ≤ r1) (hr3 : 0 ≤ r3) (hr : r0 + r1 + r3 = 1)
    (hk0 : 0 ≤ k0) (hk1 : 0 ≤ k1) (hk : k0 + k1 = 1)
    (hma0 : ma0.ok) (hma1 : ma1.ok) (hmb0 : mb0.ok)
    (hJ : ∀ r < 2, J r = X r * Y0 * ar + X r * F0 + Y0 * E r + Z r)
    (hJa : ∀ r < 2, -ar ≤ J r)
    (hJb : ∀ r < 2, lc * ld * X r * Y0 - (lc * ld - ar) ≤ J r)
    (hE : ∀ r < 2, |E r| ≤ gc * lc * (1 - X r ^ 2))
    (hF : |F0| ≤ gd * ld * (1 - Y0 ^ 2))
    (hZ : ∀ r < 2, |Z r| ≤ 1/2 * ((lc * (1 - X r ^ 2)) * (ld * (1 - Y0 ^ 2)))) :
    (r1 * (lc * ld) + r3 * ar) * ((X 0 + X 1) * Y0)
      + (-r0 * ar * 2 - r1 * (lc * ld - ar) * 2)
      - (r3 * gc * lc * (ma0.m0 * 1 + ma0.sth) + r3 * W * (lc * ld) * k0 * 1) * (1 - X 0 ^ 2)
      - (r3 * gc * lc * (ma1.m0 * 1 + ma1.sth) + r3 * W * (lc * ld) * k0 * 1) * (1 - X 1 ^ 2)
      - r3 * gc * lc * (ma0.sinv + ma1.sinv) * Y0 ^ 2
      - (r3 * gd * ld * (mb0.m0 * 2 + mb0.sth) + r3 * W * (lc * ld) * k1 * 2) * (1 - Y0 ^ 2)
      - r3 * gd * ld * mb0.sinv * (X 0 + X 1) ^ 2
    ≤ J 0 + J 1 := by
  have hX0 := hX 0 (by norm_num); have hX1 := hX 1 (by norm_num)
  have t0 : ∀ r < 2, 0 ≤ 1 - X r ^ 2 := fun r hr => by nlinarith [abs_le.mp (hX r hr), sq_abs (X r)]
  have t1 : ∀ r < 2, 1 - X r ^ 2 ≤ 1 := fun r _ => by nlinarith [sq_nonneg (X r)]
  have u0 : 0 ≤ 1 - Y0 ^ 2 := by nlinarith [abs_le.mp hY, sq_abs Y0]
  have u1 : 1 - Y0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg Y0]
  have hXs : |X 0 + X 1| ≤ 2 := (abs_add_le _ _).trans (by linarith)
  have hG1 : 0 ≤ gc * lc := mul_nonneg hgc hlc
  have hG2 : 0 ≤ gd * ld := mul_nonneg hgd hld
  have sE0 := side_bound hma0 hY (t0 0 (by norm_num)) (t1 0 (by norm_num)) hG1 (hE 0 (by norm_num))
  have sE1 := side_bound hma1 hY (t0 1 (by norm_num)) (t1 1 (by norm_num)) hG1 (hE 1 (by norm_num))
  have sF0 := side_bound hmb0 hXs u0 u1 hG2 hF
  have cz : ∀ r < 2, -(W * (lc * ld) * (k0 * (1 - X r ^ 2) + k1 * (1 - Y0 ^ 2))) ≤ Z r :=
    fun r hr => cross_bound (mul_nonneg hlc hld) (hX r hr) hY hW hk0 hk1 hk (hZ r hr) rfl hlc hld
  have z0 := cz 0 (by norm_num); have z1 := cz 1 (by norm_num)
  set S := J 0 + J 1 with hSdef
  have hS : S = ar * ((X 0 + X 1) * Y0) + (Y0 * E 0 + Y0 * E 1) + (X 0 + X 1) * F0 + (Z 0 + Z 1) := by
    rw [hSdef, hJ 0 (by norm_num), hJ 1 (by norm_num)]
    ring
  set L3 := ar * ((X 0 + X 1) * Y0)
      - gc * lc * ((ma0.m0 * 1 + ma0.sth) * (1 - X 0 ^ 2) + ma0.sinv * Y0 ^ 2)
      - gc * lc * ((ma1.m0 * 1 + ma1.sth) * (1 - X 1 ^ 2) + ma1.sinv * Y0 ^ 2)
      - gd * ld * ((mb0.m0 * 2 + mb0.sth) * (1 - Y0 ^ 2) + mb0.sinv * (X 0 + X 1) ^ 2)
      - W * (lc * ld) * (k0 * (1 - X 0 ^ 2) + k1 * (1 - Y0 ^ 2))
      - W * (lc * ld) * (k0 * (1 - X 1 ^ 2) + k1 * (1 - Y0 ^ 2)) with hL3
  have hB3 : L3 ≤ S := by rw [hS, hL3]; linarith
  have hB0 : -ar * 2 ≤ S := by
    have := hJa 0 (by norm_num); have := hJa 1 (by norm_num)
    linarith
  have hB1 : lc * ld * ((X 0 + X 1) * Y0) - (lc * ld - ar) * 2 ≤ S := by
    have := hJb 0 (by norm_num); have := hJb 1 (by norm_num)
    linarith
  have m0 := mul_le_mul_of_nonneg_left hB0 hr0
  have m1 := mul_le_mul_of_nonneg_left hB1 hr1
  have m3 := mul_le_mul_of_nonneg_left hB3 hr3
  have hSS : r0 * S + r1 * S + r3 * S = S := by rw [← add_mul, ← add_mul, hr, one_mul]
  rw [hL3] at m3
  linarith [m0, m1, m3, hSS]

end L221
