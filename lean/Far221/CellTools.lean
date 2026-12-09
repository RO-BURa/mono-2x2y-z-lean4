/-
  Far221.CellTools — one-dimensional tools for the cell inequality (stage 3):
  * a criterion for a quadratic to be nonnegative on an interval (checked on rationals by the kernel),
  * integrals of clamped linear functions φ(s) = max 0 (min H (α − β s)),
  * the bathtub (switch) lemma for antitone weights,
  * the sharp bathtub bound |∫ (u − x) φ| ≤ γ ℓ (1 − x²) for clamped φ, given an exact check of γ.
-/
import Far221.Glue

open MeasureTheory Set

noncomputable section

namespace L221

/-! ## Nonnegativity of a quadratic on an interval -/

lemma quad_concave {A0 A1 A2 lo hi p : ℝ} (hA2 : A2 ≤ 0)
    (h0 : 0 ≤ A0 + A1 * lo + A2 * lo ^ 2) (h1 : 0 ≤ A0 + A1 * hi + A2 * hi ^ 2)
    (hp : lo ≤ p) (hp' : p ≤ hi) : 0 ≤ A0 + A1 * p + A2 * p ^ 2 := by
  rcases eq_or_lt_of_le (hp.trans hp') with e | hlt
  · have : p = lo := le_antisymm (e ▸ hp') hp
    rw [this]; exact h0
  · have key : (hi - lo) * (A0 + A1 * p + A2 * p ^ 2)
        = (hi - p) * (A0 + A1 * lo + A2 * lo ^ 2) + (p - lo) * (A0 + A1 * hi + A2 * hi ^ 2)
          + (-A2) * ((p - lo) * (hi - p)) * (hi - lo) := by ring
    have t1 := mul_nonneg (sub_nonneg.2 hp') h0
    have t2 := mul_nonneg (sub_nonneg.2 hp) h1
    have t3 := mul_nonneg (mul_nonneg (neg_nonneg.2 hA2)
      (mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 hp'))) (sub_nonneg.2 (hp.trans hp'))
    have h : 0 ≤ (hi - lo) * (A0 + A1 * p + A2 * p ^ 2) := by rw [key]; linarith
    exact (mul_nonneg_iff_of_pos_left (sub_pos.2 hlt)).mp h

lemma quad_nonneg {A0 A1 A2 lo hi : ℝ}
    (h0 : 0 ≤ A0 + A1 * lo + A2 * lo ^ 2) (h1 : 0 ≤ A0 + A1 * hi + A2 * hi ^ 2)
    (hc : A2 ≤ 0 ∨ A1 ^ 2 ≤ 4 * A0 * A2 ∨ 0 ≤ 2 * A2 * lo + A1 ∨ 2 * A2 * hi + A1 ≤ 0)
    {p : ℝ} (hp : lo ≤ p) (hp' : p ≤ hi) : 0 ≤ A0 + A1 * p + A2 * p ^ 2 := by
  rcases le_or_gt A2 0 with hA2 | hA2
  · exact quad_concave hA2 h0 h1 hp hp'
  rcases hc with h | h | h | h
  · linarith
  · by_contra hneg
    have hneg : A0 + A1 * p + A2 * p ^ 2 < 0 := lt_of_not_ge hneg
    nlinarith [sq_nonneg (2 * A2 * p + A1), mul_pos hA2 (neg_pos.2 hneg)]
  · have e : A0 + A1 * p + A2 * p ^ 2 - (A0 + A1 * lo + A2 * lo ^ 2)
        = (p - lo) * (A1 + A2 * (p + lo)) := by ring
    have h2 : 0 ≤ A1 + A2 * (p + lo) := by nlinarith [mul_nonneg hA2.le (sub_nonneg.2 hp)]
    nlinarith [mul_nonneg (sub_nonneg.2 hp) h2]
  · have e : A0 + A1 * p + A2 * p ^ 2 - (A0 + A1 * hi + A2 * hi ^ 2)
        = (hi - p) * (-(A1 + A2 * (p + hi))) := by ring
    have h2 : 0 ≤ -(A1 + A2 * (p + hi)) := by nlinarith [mul_nonneg hA2.le (sub_nonneg.2 hp')]
    nlinarith [mul_nonneg (sub_nonneg.2 hp') h2]

/-! ## Integrals of clamped linear functions -/

lemma int_lin (l β a b : ℝ) :
    ∫ s in a..b, (l - β * s) = l * (b - a) - β * (b ^ 2 - a ^ 2) / 2 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun s : ℝ => β * s).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  ring

lemma int_pos (l β a m : ℝ) (hβ : 0 < β) (ham : a ≤ m) :
    ∫ s in a..m, max (l - β * s) 0
      = (max (l - β * a) 0 ^ 2 - max (l - β * m) 0 ^ 2) / (2 * β) := by
  set z := l / β with hz
  have hzβ : β * z = l := by rw [hz]; field_simp
  have hc : Continuous fun s : ℝ => max (l - β * s) 0 := by fun_prop
  rcases le_or_gt z a with h1 | h1
  · have e : EqOn (fun s => max (l - β * s) 0) (fun _ => (0:ℝ)) (uIcc a m) := by
      intro s hs; rw [uIcc_of_le ham] at hs
      apply max_eq_right; nlinarith [mul_le_mul_of_nonneg_left (h1.trans hs.1) hβ.le]
    rw [intervalIntegral.integral_congr e]
    rw [max_eq_right (by nlinarith [mul_le_mul_of_nonneg_left h1 hβ.le] : l - β * a ≤ 0),
      max_eq_right (by nlinarith [mul_le_mul_of_nonneg_left (h1.trans ham) hβ.le] : l - β * m ≤ 0)]
    simp
  rcases le_or_gt m z with h2 | h2
  · have e : EqOn (fun s => max (l - β * s) 0) (fun s => l - β * s) (uIcc a m) := by
      intro s hs; rw [uIcc_of_le ham] at hs
      apply max_eq_left; nlinarith [mul_le_mul_of_nonneg_left (hs.2.trans h2) hβ.le]
    rw [intervalIntegral.integral_congr e, int_lin,
      max_eq_left (by nlinarith [mul_le_mul_of_nonneg_left (ham.trans h2) hβ.le] : 0 ≤ l - β * a),
      max_eq_left (by nlinarith [mul_le_mul_of_nonneg_left h2 hβ.le] : 0 ≤ l - β * m)]
    field_simp; ring
  · rw [← intervalIntegral.integral_add_adjacent_intervals (b := z) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
    have e1 : EqOn (fun s => max (l - β * s) 0) (fun s => l - β * s) (uIcc a z) := by
      intro s hs; rw [uIcc_of_le h1.le] at hs
      apply max_eq_left; nlinarith [mul_le_mul_of_nonneg_left hs.2 hβ.le]
    have e2 : EqOn (fun s => max (l - β * s) 0) (fun _ => (0:ℝ)) (uIcc z m) := by
      intro s hs; rw [uIcc_of_le h2.le] at hs
      apply max_eq_right; nlinarith [mul_le_mul_of_nonneg_left hs.1 hβ.le]
    rw [intervalIntegral.integral_congr e1, intervalIntegral.integral_congr e2, int_lin,
      max_eq_left (by nlinarith [mul_le_mul_of_nonneg_left h1.le hβ.le] : 0 ≤ l - β * a),
      max_eq_right (by nlinarith [mul_le_mul_of_nonneg_left h2.le hβ.le] : l - β * m ≤ 0)]
    simp only [intervalIntegral.integral_zero, add_zero]
    rw [← hzβ]; field_simp; ring

/-- the clamped linear function max 0 (min H (α − β s)) -/
def clampF (α β H s : ℝ) : ℝ := max 0 (min H (α - β * s))

lemma clampF_eq {α β H : ℝ} (hH : 0 ≤ H) (s : ℝ) :
    clampF α β H s = max (α - β * s) 0 - max (α - H - β * s) 0 := by
  unfold clampF
  rcases le_total (α - β * s) 0 with h | h
  · rw [min_eq_right (h.trans hH), max_eq_left h, max_eq_right h,
      max_eq_right (by linarith : α - H - β * s ≤ 0)]; ring
  rcases le_total (α - β * s) H with h' | h'
  · rw [min_eq_right h', max_eq_right h, max_eq_left h,
      max_eq_right (by linarith : α - H - β * s ≤ 0)]; ring
  · rw [min_eq_left h', max_eq_right hH, max_eq_left h,
      max_eq_left (by linarith : 0 ≤ α - H - β * s)]; ring

lemma clampF_cont (α β H : ℝ) : Continuous (clampF α β H) := by unfold clampF; fun_prop

lemma clampF_anti {α β H : ℝ} (hβ : 0 ≤ β) : Antitone (clampF α β H) := by
  intro s t hst; unfold clampF
  exact max_le_max le_rfl (min_le_min le_rfl (by nlinarith [mul_le_mul_of_nonneg_left hst hβ]))

lemma int_clampF {α β H a m : ℝ} (hβ : 0 < β) (hH : 0 ≤ H) (ham : a ≤ m) :
    ∫ s in a..m, clampF α β H s
      = (max (α - β * a) 0 ^ 2 - max (α - β * m) 0 ^ 2
          - (max (α - H - β * a) 0 ^ 2 - max (α - H - β * m) 0 ^ 2)) / (2 * β) := by
  have e : EqOn (clampF α β H) (fun s => max (α - β * s) 0 - max (α - H - β * s) 0) (uIcc a m) :=
    fun s _ => clampF_eq hH s
  rw [intervalIntegral.integral_congr e,
    intervalIntegral.integral_sub ((by fun_prop : Continuous fun s : ℝ => max (α - β * s) 0).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun s : ℝ => max (α - H - β * s) 0).intervalIntegrable _ _),
    int_pos _ _ _ _ hβ ham, int_pos _ _ _ _ hβ ham]
  ring

/-! ## The exact check of a bathtub constant -/

def posR (z : ℝ) : ℝ := max z 0

/-- β·(2Φ(m) − 2pΦ(b)) for the clamp, written in c₁ = α − βa, c₂ = α − H − βa, D = βℓ, m = a + pℓ -/
def Vexpr (c1 c2 D p : ℝ) : ℝ :=
  posR c1 ^ 2 * (1 - p) - posR (c1 - D * p) ^ 2 - posR c2 ^ 2 * (1 - p) + posR (c2 - D * p) ^ 2
    + p * posR (c1 - D) ^ 2 - p * posR (c2 - D) ^ 2

def quadOK (lo hi A0 A1 A2 : ℚ) : Bool :=
  decide (hi < lo) ||
    (decide (0 ≤ A0 + A1 * lo + A2 * lo ^ 2) && decide (0 ≤ A0 + A1 * hi + A2 * hi ^ 2) &&
      (decide (A2 ≤ 0) || decide (A1 ^ 2 ≤ 4 * A0 * A2) || decide (0 ≤ 2 * A2 * lo + A1) ||
        decide (2 * A2 * hi + A1 ≤ 0)))

lemma quadOK_sound {lo hi A0 A1 A2 : ℚ} (h : quadOK lo hi A0 A1 A2 = true) {p : ℝ}
    (hp : (lo : ℝ) ≤ p) (hp' : p ≤ (hi : ℝ)) :
    0 ≤ (A0 : ℝ) + A1 * p + A2 * p ^ 2 := by
  unfold quadOK at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨⟨h0, h1⟩, hc⟩
  · have : (hi : ℝ) < lo := by exact_mod_cast h
    linarith
  · have h0' : (0:ℝ) ≤ (A0 : ℝ) + A1 * lo + A2 * (lo : ℝ) ^ 2 := by exact_mod_cast h0
    have h1' : (0:ℝ) ≤ (A0 : ℝ) + A1 * hi + A2 * (hi : ℝ) ^ 2 := by exact_mod_cast h1
    have hc' : (A2 : ℝ) ≤ 0 ∨ (A1 : ℝ) ^ 2 ≤ 4 * A0 * A2 ∨ 0 ≤ 2 * (A2 : ℝ) * lo + A1 ∨
        2 * (A2 : ℝ) * hi + A1 ≤ 0 := by
      rcases hc with ((h | h) | h) | h
      · left; exact_mod_cast h
      · right; left; exact_mod_cast h
      · right; right; left; exact_mod_cast h
      · right; right; right; exact_mod_cast h
    exact quad_nonneg h0' h1' hc' hp hp'

def checkV (c1 c2 D g : ℚ) : Bool :=
  quadOK 0 (min 1 (c2 / D)) (-(max c1 0 ^ 2 - max c2 0 ^ 2) - (c2 ^ 2 - c1 ^ 2))
      (4 * g * D + (max c1 0 ^ 2 - max c2 0 ^ 2) - (max (c1 - D) 0 ^ 2 - max (c2 - D) 0 ^ 2)
        - 2 * D * (c1 - c2)) (-4 * g * D) &&
    quadOK (max 0 (c2 / D)) (min 1 (c1 / D)) (-(max c1 0 ^ 2 - max c2 0 ^ 2) + c1 ^ 2)
      (4 * g * D + (max c1 0 ^ 2 - max c2 0 ^ 2) - (max (c1 - D) 0 ^ 2 - max (c2 - D) 0 ^ 2)
        - 2 * c1 * D) (-4 * g * D + D ^ 2) &&
    quadOK (max 0 (c1 / D)) 1 (-(max c1 0 ^ 2 - max c2 0 ^ 2))
      (4 * g * D + (max c1 0 ^ 2 - max c2 0 ^ 2) - (max (c1 - D) 0 ^ 2 - max (c2 - D) 0 ^ 2))
      (-4 * g * D)

theorem checkV_sound {c1 c2 D g : ℚ} (h : checkV c1 c2 D g = true) (h12 : c2 ≤ c1) (hD : 0 < D)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Vexpr c1 c2 D p ≤ 4 * (g : ℝ) * D * p * (1 - p) := by
  unfold checkV at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hI, hII⟩, hIII⟩ := h
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  have h12' : (c2 : ℝ) ≤ c1 := by exact_mod_cast h12
  unfold Vexpr posR
  rcases le_total p ((c2 : ℝ) / D) with hpa | hpa
  · -- piece I: both clamps active
    have e2 : (c2 : ℝ) - D * p ≥ 0 := by
      have := (le_div_iff₀ hD').mp hpa; linarith
    have e1 : (c1 : ℝ) - D * p ≥ 0 := by linarith
    have q := quadOK_sound hI (p := p) (by push_cast; exact hp0)
      (by push_cast; exact le_min hp1 hpa)
    rw [max_eq_left e1, max_eq_left e2]
    push_cast at q
    nlinarith [q]
  rcases le_total p ((c1 : ℝ) / D) with hpb | hpb
  · -- piece II
    have e2 : (c2 : ℝ) - D * p ≤ 0 := by
      have := (div_le_iff₀ hD').mp hpa; linarith
    have e1 : (c1 : ℝ) - D * p ≥ 0 := by
      have := (le_div_iff₀ hD').mp hpb; linarith
    have q := quadOK_sound hII (p := p) (by push_cast; exact max_le hp0 hpa)
      (by push_cast; exact le_min hp1 hpb)
    rw [max_eq_left e1, max_eq_right e2]
    push_cast at q
    nlinarith [q]
  · -- piece III
    have e1 : (c1 : ℝ) - D * p ≤ 0 := by
      have := (div_le_iff₀ hD').mp hpb; linarith
    have e2 : (c2 : ℝ) - D * p ≤ 0 := by linarith
    have q := quadOK_sound hIII (p := p) (by push_cast; exact max_le hp0 hpb) (by push_cast; exact hp1)
    rw [max_eq_right e1, max_eq_right e2]
    push_cast at q
    nlinarith [q]

/-! ## The bathtub (switch) lemma -/

lemma iint_of_bdd {u : ℝ → ℝ} (hum : Measurable u) {c d : ℝ} (hcd : c ≤ d)
    (hu : ∀ s ∈ Icc c d, |u s| ≤ 1) : IntervalIntegrable u volume c d := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hcd]
  exact intOn_of_bdd hum hu

lemma iint_mul_cont {u φ : ℝ → ℝ} (hum : Measurable u) (hφ : Continuous φ) {c d : ℝ} (hcd : c ≤ d)
    (hu : ∀ s ∈ Icc c d, |u s| ≤ 1) : IntervalIntegrable (fun s => u s * φ s) volume c d := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hcd]
  exact (intOn_of_bdd hum hu).mul_continuousOn hφ.continuousOn isCompact_Icc

lemma switch {φ u : ℝ → ℝ} {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b) (hφ : Continuous φ)
    (hanti : Antitone φ) (hum : Measurable u) (hu : ∀ s ∈ Icc a b, |u s| ≤ 1)
    (hint : ∫ s in a..b, u s = (m - a) - (b - m)) :
    ∫ s in a..b, u s * φ s ≤ (∫ s in a..m, φ s) - ∫ s in m..b, φ s := by
  set c := φ m with hc
  have hu1 : ∀ s ∈ Icc a m, |u s| ≤ 1 := fun s hs => hu s ⟨hs.1, hs.2.trans hmb⟩
  have hu2 : ∀ s ∈ Icc m b, |u s| ≤ 1 := fun s hs => hu s ⟨ham.trans hs.1, hs.2⟩
  have iu1 := iint_of_bdd hum ham hu1
  have iu2 := iint_of_bdd hum hmb hu2
  have iφ1 : IntervalIntegrable φ volume a m := hφ.intervalIntegrable _ _
  have iφ2 : IntervalIntegrable φ volume m b := hφ.intervalIntegrable _ _
  have iuφ1 := iint_mul_cont hum hφ ham hu1
  have iuφ2 := iint_mul_cont hum hφ hmb hu2
  have I1 : 0 ≤ ∫ s in a..m, (1 - u s) * (φ s - c) := by
    apply intervalIntegral.integral_nonneg ham
    intro s hs
    have h1 : u s ≤ 1 := (abs_le.mp (hu1 s hs)).2
    have h2 : c ≤ φ s := hanti hs.2
    exact mul_nonneg (by linarith) (by linarith)
  have I2 : 0 ≤ ∫ s in m..b, (1 + u s) * (c - φ s) := by
    apply intervalIntegral.integral_nonneg hmb
    intro s hs
    have h1 : -1 ≤ u s := (abs_le.mp (hu2 s hs)).1
    have h2 : φ s ≤ c := hanti hs.1
    exact mul_nonneg (by linarith) (by linarith)
  have E1 : ∫ s in a..m, (1 - u s) * (φ s - c)
      = (∫ s in a..m, φ s) - (∫ s in a..m, u s * φ s) - c * (m - a) + c * ∫ s in a..m, u s := by
    have e : (fun s => (1 - u s) * (φ s - c)) = fun s => ((φ s - u s * φ s) - c) + c * u s := by
      ext s; ring
    rw [e, intervalIntegral.integral_add ((iφ1.sub iuφ1).sub intervalIntegrable_const)
        (iu1.const_mul c),
      intervalIntegral.integral_sub (iφ1.sub iuφ1) intervalIntegrable_const,
      intervalIntegral.integral_sub iφ1 iuφ1, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, smul_eq_mul]
    ring
  have E2 : ∫ s in m..b, (1 + u s) * (c - φ s)
      = c * (b - m) - (∫ s in m..b, φ s) + c * (∫ s in m..b, u s) - ∫ s in m..b, u s * φ s := by
    have e : (fun s => (1 + u s) * (c - φ s)) = fun s => ((c - φ s) + c * u s) - u s * φ s := by
      ext s; ring
    rw [e, intervalIntegral.integral_sub ((intervalIntegrable_const.sub iφ2).add (iu2.const_mul c))
        iuφ2,
      intervalIntegral.integral_add (intervalIntegrable_const.sub iφ2) (iu2.const_mul c),
      intervalIntegral.integral_sub intervalIntegrable_const iφ2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, smul_eq_mul]
    ring
  have Su : ∫ s in a..b, u s = (∫ s in a..m, u s) + ∫ s in m..b, u s :=
    (intervalIntegral.integral_add_adjacent_intervals iu1 iu2).symm
  have Suφ : ∫ s in a..b, u s * φ s = (∫ s in a..m, u s * φ s) + ∫ s in m..b, u s * φ s :=
    (intervalIntegral.integral_add_adjacent_intervals iuφ1 iuφ2).symm
  rw [E1] at I1
  rw [E2] at I2
  rw [Su] at hint
  have hcc : c * ((∫ s in a..m, u s) + ∫ s in m..b, u s) = c * ((m - a) - (b - m)) := by rw [hint]
  rw [Suφ]
  nlinarith [I1, I2, hcc]

/-! ## The sharp bathtub bound for a clamp -/

lemma bathtub_upper {α β H γ a b : ℝ} (hβ : 0 < β) (hH : 0 ≤ H) (hab : a < b)
    (hV : ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      Vexpr (α - β * a) (α - H - β * a) (β * (b - a)) p ≤ 4 * γ * (β * (b - a)) * p * (1 - p))
    {u : ℝ → ℝ} (hum : Measurable u) (hu : ∀ s ∈ Icc a b, |u s| ≤ 1) :
    ∫ s in a..b, (u s - (∫ t in a..b, u t) / (b - a)) * clampF α β H s
      ≤ γ * (b - a) * (1 - ((∫ t in a..b, u t) / (b - a)) ^ 2) := by
  have hℓ : 0 < b - a := sub_pos.2 hab
  set U := ∫ t in a..b, u t with hU
  set x := U / (b - a) with hx
  have hUb : |U| ≤ b - a := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 1) (f := u)
      (fun s hs => by
        rw [Real.norm_eq_abs]; rw [uIoc_of_le hab.le] at hs; exact hu s ⟨hs.1.le, hs.2⟩)
    rw [Real.norm_eq_abs, abs_of_pos hℓ, one_mul] at this; exact this
  have hx1 : |x| ≤ 1 := by rw [hx, abs_div, abs_of_pos hℓ, div_le_one hℓ]; exact hUb
  obtain ⟨hxl, hxu⟩ := abs_le.mp hx1
  have hUx : U = x * (b - a) := by rw [hx]; field_simp
  set p := (1 + x) / 2 with hp
  have hp0 : 0 ≤ p := by rw [hp]; linarith
  have hp1 : p ≤ 1 := by rw [hp]; linarith
  set m := a + p * (b - a) with hm
  have ham : a ≤ m := by rw [hm]; nlinarith
  have hmb : m ≤ b := by rw [hm]; nlinarith
  have hint : ∫ s in a..b, u s = (m - a) - (b - m) := by
    rw [← hU, hUx, hm, hp]; ring
  have hsw := switch ham hmb (clampF_cont α β H) (clampF_anti hβ.le) hum hu hint
  have iφ : IntervalIntegrable (clampF α β H) volume a b := (clampF_cont α β H).intervalIntegrable _ _
  have iuφ := iint_mul_cont hum (clampF_cont α β H) hab.le hu
  have e1 : ∫ s in a..b, (u s - x) * clampF α β H s
      = (∫ s in a..b, u s * clampF α β H s) - x * ∫ s in a..b, clampF α β H s := by
    have e : (fun s => (u s - x) * clampF α β H s)
        = fun s => u s * clampF α β H s - x * clampF α β H s := by
      ext s; ring
    rw [e, intervalIntegral.integral_sub iuφ (iφ.const_mul x), intervalIntegral.integral_const_mul]
  have e2 : ∫ s in m..b, clampF α β H s
      = (∫ s in a..b, clampF α β H s) - ∫ s in a..m, clampF α β H s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := m)
      ((clampF_cont α β H).intervalIntegrable a m) ((clampF_cont α β H).intervalIntegrable m b)]
    ring
  rw [e1]
  rw [e2] at hsw
  -- closed forms in the variables c₁, c₂, D
  have Φm := int_clampF (α := α) hβ hH ham
  have Φb := int_clampF (α := α) hβ hH hab.le
  have hm1 : α - β * m = (α - β * a) - β * (b - a) * p := by rw [hm]; ring
  have hm2 : α - H - β * m = (α - H - β * a) - β * (b - a) * p := by rw [hm]; ring
  have hb1 : α - β * b = (α - β * a) - β * (b - a) := by ring
  have hb2 : α - H - β * b = (α - H - β * a) - β * (b - a) := by ring
  rw [hm1, hm2] at Φm
  rw [hb1, hb2] at Φb
  have hVp := hV p hp0 hp1
  unfold Vexpr posR at hVp
  have key : 2 * (∫ s in a..m, clampF α β H s) - 2 * p * (∫ s in a..b, clampF α β H s)
      = (max (α - β * a) 0 ^ 2 * (1 - p) - max (α - β * a - β * (b - a) * p) 0 ^ 2
          - max (α - H - β * a) 0 ^ 2 * (1 - p) + max (α - H - β * a - β * (b - a) * p) 0 ^ 2
          + p * max (α - β * a - β * (b - a)) 0 ^ 2 - p * max (α - H - β * a - β * (b - a)) 0 ^ 2)
        / β := by
    rw [Φm, Φb]; field_simp; ring
  have hle : 2 * (∫ s in a..m, clampF α β H s) - 2 * p * (∫ s in a..b, clampF α β H s)
      ≤ 4 * γ * (b - a) * p * (1 - p) := by
    rw [key, div_le_iff₀ hβ]
    have e3 : β * (b - a) * p = β * (b - a) * p := rfl
    nlinarith [hVp]
  have h4 : 4 * p * (1 - p) = 1 - x ^ 2 := by rw [hp]; ring
  have hfin : γ * (b - a) * (1 - x ^ 2) = 4 * γ * (b - a) * p * (1 - p) := by rw [← h4]; ring
  rw [hfin]
  have h2p : x = 2 * p - 1 := by rw [hp]; ring
  have hxΦ : x * (∫ s in a..b, clampF α β H s) = (2 * p - 1) * (∫ s in a..b, clampF α β H s) := by
    rw [h2p]
  nlinarith [hsw, hle, hxΦ]

theorem bathtub_abs {α β H γ a b : ℝ} (hβ : 0 < β) (hH : 0 ≤ H) (hab : a < b)
    (hV : ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      Vexpr (α - β * a) (α - H - β * a) (β * (b - a)) p ≤ 4 * γ * (β * (b - a)) * p * (1 - p))
    {u : ℝ → ℝ} (hum : Measurable u) (hu : ∀ s ∈ Icc a b, |u s| ≤ 1) :
    |∫ s in a..b, (u s - (∫ t in a..b, u t) / (b - a)) * clampF α β H s|
      ≤ γ * (b - a) * (1 - ((∫ t in a..b, u t) / (b - a)) ^ 2) := by
  have up := bathtub_upper hβ hH hab hV hum hu
  set U := ∫ t in a..b, u t with hU
  have hnm : Measurable (fun s => -u s) := hum.neg
  have hnu : ∀ s ∈ Icc a b, |(fun s => -u s) s| ≤ 1 := fun s hs => by
    simp only [abs_neg]; exact hu s hs
  have lo := bathtub_upper hβ hH hab hV hnm hnu
  have hneg : ∫ t in a..b, (fun s => -u s) t = -U := intervalIntegral.integral_neg
  rw [hneg] at lo
  have e : ∫ s in a..b, ((fun s => -u s) s - -U / (b - a)) * clampF α β H s
      = -∫ s in a..b, (u s - U / (b - a)) * clampF α β H s := by
    calc ∫ s in a..b, ((fun s => -u s) s - -U / (b - a)) * clampF α β H s
        = ∫ s in a..b, -((u s - U / (b - a)) * clampF α β H s) :=
          intervalIntegral.integral_congr (fun s _ => by ring)
      _ = -∫ s in a..b, (u s - U / (b - a)) * clampF α β H s := intervalIntegral.integral_neg
  rw [e] at lo
  have e' : (-U / (b - a)) ^ 2 = (U / (b - a)) ^ 2 := by ring
  rw [e'] at lo
  exact abs_le.mpr ⟨by linarith, up⟩

end L221
