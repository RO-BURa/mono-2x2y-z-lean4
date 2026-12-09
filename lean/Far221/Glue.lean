/-
  Far221.Glue — joins the far-region certificate (stage 1, `far_bound_real`) and the local lemma
  (stage 2, `local_bound`).  Result: if the CELL INEQUALITY holds (stage 3, stated below as the
  hypothesis `CellIneq`), then F(g) ≥ 1/154 for EVERY measurable ±1 colouring.
-/
import Far221.RealCore
import Far221.LocalValue

open MeasureTheory Set

noncomputable section

namespace L221

/-! ## Colourings -/

/-- g0 = colour of even numbers, g1 = colour of odd numbers (as functions of x/n), ±1 on [0,1] -/
structure Col (g0 g1 : ℝ → ℝ) : Prop where
  m0 : Measurable g0
  m1 : Measurable g1
  v0 : ∀ x ∈ Icc (0:ℝ) 1, g0 x = 1 ∨ g0 x = -1
  v1 : ∀ x ∈ Icc (0:ℝ) 1, g1 x = 1 ∨ g1 x = -1

lemma gs0_pm (x : ℝ) : gs0 x = 1 ∨ gs0 x = -1 := by
  unfold gs0 I; by_cases h : x ∈ Icc (8/77 : ℝ) (38/77) <;> simp [h] <;> norm_num
lemma gs1_pm (x : ℝ) : gs1 x = 1 ∨ gs1 x = -1 := by
  unfold gs1 I; by_cases h : x ∈ Icc (10/77 : ℝ) 1 <;> simp [h] <;> norm_num

/-- the flip sets -/
def fl0 (g0 : ℝ → ℝ) : Set ℝ := Icc 0 1 ∩ {x | g0 x ≠ gs0 x}
def fl1 (g1 : ℝ → ℝ) : Set ℝ := Icc 0 (1/2) ∩ {x | g1 x ≠ gs1 x}

lemma mfl0 {g0 : ℝ → ℝ} (h : Measurable g0) : MeasurableSet (fl0 g0) :=
  measurableSet_Icc.inter (measurableSet_eq_fun h good_gs0.meas).compl
lemma mfl1 {g1 : ℝ → ℝ} (h : Measurable g1) : MeasurableSet (fl1 g1) :=
  measurableSet_Icc.inter (measurableSet_eq_fun h good_gs1.meas).compl

/-! ## F only sees the colouring on its domain; F is even -/

lemma F_congr {g0 g1 g0' g1' : ℝ → ℝ} (h0 : ∀ x ∈ Icc (0:ℝ) 1, g0 x = g0' x)
    (h1 : ∀ x ∈ Icc (0:ℝ) (1/2), g1 x = g1' x) : F g0 g1 = F g0' g1' := by
  have hG : ∀ x ∈ Icc (0:ℝ) (1/2), g0 x + g1 x = g0' x + g1' x := fun x hx =>
    by rw [h0 x ⟨hx.1, by linarith [hx.2]⟩, h1 x hx]
  have hA : A (fun x => g0 x + g1 x) (fun x => g0 x + g1 x)
      = A (fun x => g0' x + g1' x) (fun x => g0' x + g1' x) := by
    unfold A
    refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) (fun p hp => ?_)
    simp only [SA, mem_prod] at hp
    simp only; rw [hG _ hp.1, hG _ hp.2]
  have hB : B (fun x => g0 x + g1 x) g0 = B (fun x => g0' x + g1' x) g0' := by
    unfold B
    refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) (fun p hp => ?_)
    simp only [SB, mem_prod] at hp
    simp only; rw [hG _ hp.1, h0 _ hp.2]
  unfold F; rw [hA, hB]

lemma F_neg (g0 g1 : ℝ → ℝ) : F (fun x => -g0 x) (fun x => -g1 x) = F g0 g1 := by
  have hA : A (fun x => -g0 x + -g1 x) (fun x => -g0 x + -g1 x)
      = A (fun x => g0 x + g1 x) (fun x => g0 x + g1 x) := by
    unfold A; congr 1; ext p; ring
  have hB : B (fun x => -g0 x + -g1 x) (fun x => -g0 x) = B (fun x => g0 x + g1 x) g0 := by
    unfold B; congr 1; ext p; ring
  unfold F; rw [hA, hB]

/-! ## A colouring is a flip of g* (and of −g*) -/

lemma agree0 {g0 : ℝ → ℝ} (hv : ∀ x ∈ Icc (0:ℝ) 1, g0 x = 1 ∨ g0 x = -1) :
    ∀ x ∈ Icc (0:ℝ) 1, g0 x = g0f (fl0 g0) x := by
  intro x hx
  unfold g0f u0
  by_cases h : g0 x = gs0 x
  · have : x ∉ fl0 g0 := fun hm => hm.2 h
    rw [indicator_of_notMem this]; simp [h]
  · have hm : x ∈ fl0 g0 := ⟨hx, h⟩
    rw [indicator_of_mem hm]
    rcases hv x hx with e | e <;> rcases gs0_pm x with f | f <;> simp only [e, f] at h ⊢
    all_goals (try norm_num at h)
    all_goals (try norm_num)

lemma agree1 {g1 : ℝ → ℝ} (hv : ∀ x ∈ Icc (0:ℝ) 1, g1 x = 1 ∨ g1 x = -1) :
    ∀ x ∈ Icc (0:ℝ) (1/2), g1 x = g1f (fl1 g1) x := by
  intro x hx
  unfold g1f u1
  by_cases h : g1 x = gs1 x
  · have : x ∉ fl1 g1 := fun hm => hm.2 h
    rw [indicator_of_notMem this]; simp [h]
  · have hm : x ∈ fl1 g1 := ⟨hx, h⟩
    rw [indicator_of_mem hm]
    rcases hv x ⟨hx.1, by linarith [hx.2]⟩ with e | e <;> rcases gs1_pm x with f | f <;>
      simp only [e, f] at h ⊢
    all_goals (try norm_num at h)
    all_goals (try norm_num)

lemma agree0_neg {g0 : ℝ → ℝ} (hv : ∀ x ∈ Icc (0:ℝ) 1, g0 x = 1 ∨ g0 x = -1) :
    ∀ x ∈ Icc (0:ℝ) 1, -g0 x = g0f (Icc 0 1 \ fl0 g0) x := by
  intro x hx
  unfold g0f u0
  by_cases h : g0 x = gs0 x
  · have hm : x ∈ Icc 0 1 \ fl0 g0 := ⟨hx, fun hm => hm.2 h⟩
    rw [indicator_of_mem hm, h]; ring
  · have hm : x ∉ Icc 0 1 \ fl0 g0 := fun hm => hm.2 ⟨hx, h⟩
    rw [indicator_of_notMem hm]
    rcases hv x hx with e | e <;> rcases gs0_pm x with f | f <;> simp only [e, f] at h ⊢
    all_goals (try norm_num at h)
    all_goals (try norm_num)

lemma agree1_neg {g1 : ℝ → ℝ} (hv : ∀ x ∈ Icc (0:ℝ) 1, g1 x = 1 ∨ g1 x = -1) :
    ∀ x ∈ Icc (0:ℝ) (1/2), -g1 x = g1f (Icc 0 (1/2) \ fl1 g1) x := by
  intro x hx
  unfold g1f u1
  by_cases h : g1 x = gs1 x
  · have hm : x ∈ Icc 0 (1/2) \ fl1 g1 := ⟨hx, fun hm => hm.2 h⟩
    rw [indicator_of_mem hm, h]; ring
  · have hm : x ∉ Icc 0 (1/2) \ fl1 g1 := fun hm => hm.2 ⟨hx, h⟩
    rw [indicator_of_notMem hm]
    rcases hv x ⟨hx.1, by linarith [hx.2]⟩ with e | e <;> rcases gs1_pm x with f | f <;>
      simp only [e, f] at h ⊢
    all_goals (try norm_num at h)
    all_goals (try norm_num)

/-! ## The grid of the certificate and the cell means -/

def Pl : List ℚ := [0, 1/24, 4/77, 5/77, 6/77, 1/12, 1/11, 8/77, 9/77, 1/8, 10/77, 1/7, 12/77, 1/6,
  13/77, 2/11, 5/24, 1/4, 7/24, 1/3, 3/8, 5/12, 34/77, 5/11, 11/24, 36/77, 37/77, 38/77, 1/2, 39/77,
  40/77, 41/77, 13/24, 6/11, 7/12, 5/8, 2/3, 17/24, 3/4, 19/24, 5/6, 7/8, 11/12, 23/24, 1]
def Pq (k : ℕ) : ℚ := Pl.getD k 0
def PR (k : ℕ) : ℝ := (Pq k : ℝ)
def s0 (c : ℕ) : ℚ := if 8/77 ≤ Pq c ∧ Pq (c+1) ≤ 38/77 then 1 else -1
def s1 (c : ℕ) : ℚ := if 10/77 ≤ Pq c then 1 else -1
def wn (k : ℕ) : ℚ := Far221.wA.getD k 0

theorem gP0 : Pq 0 = 0 := by decide +kernel
theorem gP28 : Pq 28 = 1/2 := by decide +kernel
theorem gP44 : Pq 44 = 1 := by decide +kernel
theorem gmono : ∀ k < 44, Pq k < Pq (k+1) := by decide +kernel
theorem grange : ∀ k < 45, 0 ≤ Pq k ∧ Pq k ≤ 1 := by decide +kernel
theorem gstr0 : ∀ c < 44, (8/77 ≤ Pq c ∧ Pq (c+1) ≤ 38/77) ∨ (Pq (c+1) ≤ 8/77 ∨ 38/77 ≤ Pq c) := by
  decide +kernel
theorem gstr1 : ∀ c < 28, 10/77 ≤ Pq c ∨ Pq (c+1) ≤ 10/77 := by decide +kernel
theorem gw0 : ∀ c < 44, wn c = (Pq (c+1) - Pq c) * s0 c := by decide +kernel
theorem gw1 : ∀ c < 28, wn (44 + c) = (Pq (c+1) - Pq c) * s1 c := by decide +kernel
theorem gw1z : ∀ c < 44, 28 ≤ c → wn (44 + c) = 0 := by decide +kernel

lemma PR_lt {k : ℕ} (hk : k < 44) : PR k < PR (k+1) := by unfold PR; exact_mod_cast gmono k hk
lemma PR_range {k : ℕ} (hk : k < 45) : 0 ≤ PR k ∧ PR k ≤ 1 := by
  unfold PR; obtain ⟨h1, h2⟩ := grange k hk; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩


lemma PR_ge {k : ℕ} {a : ℚ} (h : a ≤ Pq k) : (a : ℝ) ≤ PR k := by unfold PR; exact_mod_cast h
lemma PR_le {k : ℕ} {a : ℚ} (h : Pq k ≤ a) : PR k ≤ (a : ℝ) := by unfold PR; exact_mod_cast h

/-- mean of g over cell c -/
def cm (g : ℝ → ℝ) (c : ℕ) : ℝ := (∫ t in Icc (PR c) (PR (c+1)), g t) / (PR (c+1) - PR c)
/-- the 88 cell means used by the certificate (rows 0..43: even numbers, 44..87: odd numbers) -/
def xN (g0 g1 : ℝ → ℝ) (k : ℕ) : ℝ := if k < 44 then cm g0 k else cm g1 (k - 44)
def xm (g0 g1 : ℝ → ℝ) (i : Fin 88) : ℝ := xN g0 g1 i.val

lemma cm_bound {g : ℝ → ℝ} (hb : ∀ x ∈ Icc (0:ℝ) 1, |g x| ≤ 1) {c : ℕ} (hc : c < 44) : |cm g c| ≤ 1 := by
  have hlt := PR_lt hc
  have r1 := PR_range (k := c) (by omega); have r2 := PR_range (k := c + 1) (by omega)
  have hlen : 0 < PR (c+1) - PR c := by linarith
  unfold cm
  rw [abs_div, abs_of_pos hlen, div_le_one hlen]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (PR c) (PR (c+1))) (f := g)
    (C := 1) (by simp) (fun x hx => by
      rw [Real.norm_eq_abs]; exact hb x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  rw [Real.norm_eq_abs, Real.volume_real_Icc_of_le hlt.le, one_mul] at this
  exact this

lemma xm_bound {g0 g1 : ℝ → ℝ} (hg : Col g0 g1) (i : Fin 88) : |xm g0 g1 i| ≤ 1 := by
  have b0 : ∀ x ∈ Icc (0:ℝ) 1, |g0 x| ≤ 1 := fun x hx => by rcases hg.v0 x hx with h | h <;> simp [h]
  have b1 : ∀ x ∈ Icc (0:ℝ) 1, |g1 x| ≤ 1 := fun x hx => by rcases hg.v1 x hx with h | h <;> simp [h]
  unfold xm xN
  split_ifs with h
  · exact cm_bound b0 h
  · exact cm_bound b1 (by omega)

/-! ## g* is constant on each cell -/

lemma gs0_on_cell {c : ℕ} (hc : c < 44) {x : ℝ} (hx : x ∈ Ioo (PR c) (PR (c+1))) :
    gs0 x = (s0 c : ℝ) := by
  have hm := gmono c hc
  rcases gstr0 c hc with ⟨h1, h2⟩ | h
  · have e : s0 c = 1 := by unfold s0; rw [ite_eq_left ⟨h1, h2⟩]
    rw [e, Rat.cast_one]
    have a1 : (8/77 : ℝ) ≤ PR c := by have := PR_ge h1; norm_num at this; exact this
    have a2 : PR (c+1) ≤ 38/77 := by have := PR_le h2; norm_num at this; exact this
    exact gs0_pos (by linarith [hx.1]) (by linarith [hx.2])
  · have e : s0 c = -1 := by
      unfold s0; rw [ite_eq_right]; rintro ⟨h1, h2⟩
      rcases h with h | h
      · have : Pq c < 8/77 := lt_of_lt_of_le hm h; linarith
      · have : 38/77 < Pq (c+1) := lt_of_le_of_lt h hm; linarith
    rw [e]; push_cast
    rcases h with h | h
    · have a : PR (c+1) ≤ 8/77 := by have := PR_le h; norm_num at this; exact this
      exact gs0_neg (Or.inl (by linarith [hx.2]))
    · have a : (38/77 : ℝ) ≤ PR c := by have := PR_ge h; norm_num at this; exact this
      exact gs0_neg (Or.inr (by linarith [hx.1]))

lemma gs1_on_cell {c : ℕ} (hc : c < 28) {x : ℝ} (hx : x ∈ Ioo (PR c) (PR (c+1))) :
    gs1 x = (s1 c : ℝ) := by
  have hm := gmono c (by omega)
  have hr := PR_range (k := c + 1) (by omega)
  rcases gstr1 c hc with h | h
  · have e : s1 c = 1 := by unfold s1; rw [ite_eq_left h]
    rw [e, Rat.cast_one]
    have a : (10/77 : ℝ) ≤ PR c := by have := PR_ge h; norm_num at this; exact this
    exact gs1_pos (by linarith [hx.1]) (by linarith [hx.2, hr.2])
  · have e : s1 c = -1 := by
      unfold s1; rw [ite_eq_right]; intro h1
      have : Pq c < 10/77 := lt_of_lt_of_le hm h; linarith
    rw [e]; push_cast
    have a : PR (c+1) ≤ 10/77 := by have := PR_le h; norm_num at this; exact this
    exact gs1_neg (by linarith [hx.2])

lemma fl0_sub (g0 : ℝ → ℝ) : fl0 g0 ⊆ Icc 0 1 := inter_subset_left
lemma fl1_sub (g1 : ℝ → ℝ) : fl1 g1 ⊆ Icc 0 (1/2) := inter_subset_left

/-! ## The certificate's linear form is the overlap with g* -/

lemma intOn_of_bdd {f : ℝ → ℝ} (hm : Measurable f) {a b : ℝ} (hb : ∀ x ∈ Icc a b, |f x| ≤ 1) :
    IntegrableOn f (Icc a b) := by
  apply Measure.integrableOn_of_bounded (M := 1) (vol_Icc_ne_top a b) hm.aestronglyMeasurable
  rw [ae_restrict_iff' measurableSet_Icc]
  exact Filter.Eventually.of_forall (fun x hx => by rw [Real.norm_eq_abs]; exact hb x hx)

lemma pm_abs {y : ℝ} (h : y = 1 ∨ y = -1) : |y| ≤ 1 := by rcases h with h | h <;> simp [h]

lemma prod_pm {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) : |a * b| ≤ 1 := by
  rcases ha with h | h <;> rcases hb with h' | h' <;> simp [h, h']

lemma cell0 {g0 : ℝ → ℝ} (hm : Measurable g0) (hb : ∀ x ∈ Icc (0:ℝ) 1, |g0 x| ≤ 1) {c : ℕ}
    (hc : c < 44) : (wn c : ℝ) * cm g0 c = ∫ x in PR c..PR (c+1), gs0 x * g0 x := by
  have hlt := PR_lt hc
  have hlen : PR (c+1) - PR c ≠ 0 := (sub_pos.mpr hlt).ne'
  have hw : (wn c : ℝ) = (PR (c+1) - PR c) * (s0 c : ℝ) := by
    unfold PR; rw [gw0 c hc]; push_cast; ring
  rw [intervalIntegral.integral_of_le hlt.le, ← integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioo]
  have e : ∫ x in Ioo (PR c) (PR (c+1)), gs0 x * g0 x
      = ∫ x in Ioo (PR c) (PR (c+1)), (s0 c : ℝ) * g0 x :=
    setIntegral_congr_fun measurableSet_Ioo (fun x hx => by rw [gs0_on_cell hc hx])
  rw [e, ← integral_Icc_eq_integral_Ioo, integral_const_mul, hw]
  unfold cm
  field_simp

lemma cell1 {g1 : ℝ → ℝ} (hm : Measurable g1) (hb : ∀ x ∈ Icc (0:ℝ) 1, |g1 x| ≤ 1) {c : ℕ}
    (hc : c < 28) : (wn (44 + c) : ℝ) * cm g1 c = ∫ x in PR c..PR (c+1), gs1 x * g1 x := by
  have hlt := PR_lt (k := c) (by omega)
  have hlen : PR (c+1) - PR c ≠ 0 := (sub_pos.mpr hlt).ne'
  have hw : (wn (44 + c) : ℝ) = (PR (c+1) - PR c) * (s1 c : ℝ) := by
    unfold PR; rw [gw1 c hc]; push_cast; ring
  rw [intervalIntegral.integral_of_le hlt.le, ← integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioo]
  have e : ∫ x in Ioo (PR c) (PR (c+1)), gs1 x * g1 x
      = ∫ x in Ioo (PR c) (PR (c+1)), (s1 c : ℝ) * g1 x :=
    setIntegral_congr_fun measurableSet_Ioo (fun x hx => by rw [gs1_on_cell hc hx])
  rw [e, ← integral_Icc_eq_integral_Ioo, integral_const_mul, hw]
  unfold cm
  field_simp

lemma PR0 : PR 0 = 0 := by unfold PR; rw [gP0]; simp
lemma PR28 : PR 28 = 1/2 := by unfold PR; rw [gP28]; push_cast; ring
lemma PR44 : PR 44 = 1 := by unfold PR; rw [gP44]; simp

lemma sum0 {g0 : ℝ → ℝ} (hm : Measurable g0) (hv : ∀ x ∈ Icc (0:ℝ) 1, g0 x = 1 ∨ g0 x = -1) :
    ∑ c ∈ Finset.range 44, (wn c : ℝ) * cm g0 c = ∫ x in Icc (0:ℝ) 1, gs0 x * g0 x := by
  have hb : ∀ x ∈ Icc (0:ℝ) 1, |g0 x| ≤ 1 := fun x hx => pm_abs (hv x hx)
  have hp : ∀ x ∈ Icc (0:ℝ) 1, |gs0 x * g0 x| ≤ 1 := fun x hx => prod_pm (gs0_pm x) (hv x hx)
  have e : ∑ c ∈ Finset.range 44, (wn c : ℝ) * cm g0 c
      = ∑ c ∈ Finset.range 44, ∫ x in PR c..PR (c+1), gs0 x * g0 x :=
    Finset.sum_congr rfl (fun c hc => cell0 hm hb (Finset.mem_range.mp hc))
  rw [e, intervalIntegral.sum_integral_adjacent_intervals (a := PR) (fun k hk => ?_)]
  · rw [PR0, PR44, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  · have hlt := PR_lt hk
    have r1 := PR_range (k := k) (by omega); have r2 := PR_range (k := k + 1) (by omega)
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le]
    exact intOn_of_bdd (good_gs0.meas.mul hm)
      (fun x hx => hp x ⟨by linarith [hx.1], by linarith [hx.2]⟩)

lemma sum1 {g1 : ℝ → ℝ} (hm : Measurable g1) (hv : ∀ x ∈ Icc (0:ℝ) 1, g1 x = 1 ∨ g1 x = -1) :
    ∑ c ∈ Finset.range 44, (wn (44 + c) : ℝ) * cm g1 c = ∫ x in Icc (0:ℝ) (1/2), gs1 x * g1 x := by
  have hb : ∀ x ∈ Icc (0:ℝ) 1, |g1 x| ≤ 1 := fun x hx => pm_abs (hv x hx)
  have hp : ∀ x ∈ Icc (0:ℝ) 1, |gs1 x * g1 x| ≤ 1 := fun x hx => prod_pm (gs1_pm x) (hv x hx)
  have hsplit : ∑ c ∈ Finset.range 44, (wn (44 + c) : ℝ) * cm g1 c
      = ∑ c ∈ Finset.range 28, (wn (44 + c) : ℝ) * cm g1 c
        + ∑ c ∈ Finset.range 16, (wn (44 + (28 + c)) : ℝ) * cm g1 (28 + c) :=
    Finset.sum_range_add (fun c => (wn (44 + c) : ℝ) * cm g1 c) 28 16
  have z : ∑ c ∈ Finset.range 16, (wn (44 + (28 + c)) : ℝ) * cm g1 (28 + c) = 0 := by
    apply Finset.sum_eq_zero; intro c hc
    have hc' := Finset.mem_range.mp hc
    rw [gw1z (28 + c) (by omega) (by omega)]; simp
  rw [hsplit, z, add_zero]
  have e : ∑ c ∈ Finset.range 28, (wn (44 + c) : ℝ) * cm g1 c
      = ∑ c ∈ Finset.range 28, ∫ x in PR c..PR (c+1), gs1 x * g1 x :=
    Finset.sum_congr rfl (fun c hc => cell1 hm hb (Finset.mem_range.mp hc))
  rw [e, intervalIntegral.sum_integral_adjacent_intervals (a := PR) (fun k hk => ?_)]
  · rw [PR0, PR28, intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
  · have hlt := PR_lt (k := k) (by omega)
    have r1 := PR_range (k := k) (by omega); have r2 := PR_range (k := k + 1) (by omega)
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le]
    exact intOn_of_bdd (good_gs1.meas.mul hm)
      (fun x hx => hp x ⟨by linarith [hx.1], by linarith [hx.2]⟩)

lemma overlap0 {g0 g1 : ℝ → ℝ} (hg : Col g0 g1) :
    ∫ x in Icc (0:ℝ) 1, gs0 x * g0 x = 1 - 2 * volume.real (fl0 g0) := by
  have hpt : ∀ x ∈ Icc (0:ℝ) 1, gs0 x * g0 x = 1 - 2 * (fl0 g0).indicator (fun _ => (1:ℝ)) x := by
    intro x hx
    by_cases h : g0 x = gs0 x
    · have : x ∉ fl0 g0 := fun hm => hm.2 h
      rw [indicator_of_notMem this, h]
      rcases gs0_pm x with f | f <;> rw [f] <;> norm_num
    · have hm : x ∈ fl0 g0 := ⟨hx, h⟩
      rw [indicator_of_mem hm]
      rcases hg.v0 x hx with e | e <;> rcases gs0_pm x with f | f <;> simp only [e, f] at h ⊢
      all_goals (try norm_num at h)
      all_goals (try norm_num)
  rw [setIntegral_congr_fun measurableSet_Icc hpt]
  have i1 : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Icc (0:ℝ) 1) :=
    (good_const 1).integrableOn (vol_Icc_ne_top 0 1)
  have i2 : IntegrableOn (fun x => 2 * (fl0 g0).indicator (fun _ => (1:ℝ)) x) (Icc (0:ℝ) 1) :=
    (((good_const 1).indicator (mfl0 hg.m0)).const_mul 2).integrableOn (vol_Icc_ne_top 0 1)
  rw [integral_sub i1 i2, integral_const_mul, setIntegral_indicator (mfl0 hg.m0), setIntegral_const,
    setIntegral_const, Set.inter_eq_right.mpr (fl0_sub g0), Real.volume_real_Icc_of_le zero_le_one]
  simp

lemma overlap1 {g0 g1 : ℝ → ℝ} (hg : Col g0 g1) :
    ∫ x in Icc (0:ℝ) (1/2), gs1 x * g1 x = 1/2 - 2 * volume.real (fl1 g1) := by
  have hpt : ∀ x ∈ Icc (0:ℝ) (1/2),
      gs1 x * g1 x = 1 - 2 * (fl1 g1).indicator (fun _ => (1:ℝ)) x := by
    intro x hx
    by_cases h : g1 x = gs1 x
    · have : x ∉ fl1 g1 := fun hm => hm.2 h
      rw [indicator_of_notMem this, h]
      rcases gs1_pm x with f | f <;> rw [f] <;> norm_num
    · have hm : x ∈ fl1 g1 := ⟨hx, h⟩
      rw [indicator_of_mem hm]
      rcases hg.v1 x ⟨hx.1, by linarith [hx.2]⟩ with e | e <;> rcases gs1_pm x with f | f <;>
        simp only [e, f] at h ⊢
      all_goals (try norm_num at h)
      all_goals (try norm_num)
  rw [setIntegral_congr_fun measurableSet_Icc hpt]
  have i1 : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Icc (0:ℝ) (1/2)) :=
    (good_const 1).integrableOn (vol_Icc_ne_top 0 (1/2))
  have i2 : IntegrableOn (fun x => 2 * (fl1 g1).indicator (fun _ => (1:ℝ)) x) (Icc (0:ℝ) (1/2)) :=
    (((good_const 1).indicator (mfl1 hg.m1)).const_mul 2).integrableOn (vol_Icc_ne_top 0 (1/2))
  rw [integral_sub i1 i2, integral_const_mul, setIntegral_indicator (mfl1 hg.m1), setIntegral_const,
    setIntegral_const, Set.inter_eq_right.mpr (fl1_sub g1),
    Real.volume_real_Icc_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
  simp

/-- w·x = ∫ g*·g = 3/2 − 2·(measure of the flipped set) -/
theorem lin_identity {g0 g1 : ℝ → ℝ} (hg : Col g0 g1) :
    ∑ i, (Far221.wv i : ℝ) * xm g0 g1 i
      = 3/2 - 2 * (volume.real (fl0 g0) + volume.real (fl1 g1)) := by
  have e1 : ∑ i, (Far221.wv i : ℝ) * xm g0 g1 i
      = ∑ k ∈ Finset.range 88, (wn k : ℝ) * xN g0 g1 k :=
    Fin.sum_univ_eq_sum_range (fun k => (wn k : ℝ) * xN g0 g1 k) 88
  have e2 : ∑ k ∈ Finset.range 88, (wn k : ℝ) * xN g0 g1 k
      = ∑ k ∈ Finset.range 44, (wn k : ℝ) * xN g0 g1 k
        + ∑ k ∈ Finset.range 44, (wn (44 + k) : ℝ) * xN g0 g1 (44 + k) :=
    Finset.sum_range_add (fun k => (wn k : ℝ) * xN g0 g1 k) 44 44
  have e3 : ∑ k ∈ Finset.range 44, (wn k : ℝ) * xN g0 g1 k
      = ∑ k ∈ Finset.range 44, (wn k : ℝ) * cm g0 k :=
    Finset.sum_congr rfl (fun k hk => by
      unfold xN; rw [ite_eq_left (Finset.mem_range.mp hk)])
  have e4 : ∑ k ∈ Finset.range 44, (wn (44 + k) : ℝ) * xN g0 g1 (44 + k)
      = ∑ k ∈ Finset.range 44, (wn (44 + k) : ℝ) * cm g1 k :=
    Finset.sum_congr rfl (fun k _ => by
      unfold xN; rw [ite_eq_right (by omega : ¬ (44 + k < 44)), Nat.add_sub_cancel_left])
  rw [e1, e2, e3, e4, sum0 hg.m0 hg.v0, sum1 hg.m1 hg.v1, overlap0 hg, overlap1 hg]
  ring

/-! ## The conditional main theorem -/

/-- STAGE 3 (to be formalised): the cell inequality.  For every colouring, F is bounded below by
the certificate's quadratic form at the 88 cell means. -/
def CellIneq : Prop := ∀ g0 g1 : ℝ → ℝ, Col g0 g1 →
  1/8 + (Far221.Cc : ℝ) + Far221.qfX (fun i j => (Far221.Qm i j : ℝ)) (xm g0 g1) ≤ F g0 g1

lemma Bnd_real : (Far221.Bnd : ℝ) = (1999/1386 : ℝ)^2 := by
  have h : Far221.Bnd = (1999/1386 : ℚ)^2 := by decide +kernel
  rw [h]; push_cast; ring

/-- MAIN THEOREM (conditional on the cell inequality): every measurable ±1 colouring has
F ≥ 1/154, i.e. at least n²/616 + O(n) monochromatic ordered solutions of 2x+2y=z. -/
theorem main_conditional (hcell : CellIneq) {g0 g1 : ℝ → ℝ} (hg : Col g0 g1) :
    1/154 ≤ F g0 g1 := by
  by_cases hs : volume.real (fl0 g0) + volume.real (fl1 g1) ≤ 20/693
  · -- close to g*: local lemma
    rw [F_congr (agree0 hg.v0) (agree1 hg.v1)]
    exact local_bound (mfl0 hg.m0) (mfl1 hg.m1) (fl0_sub g0) (fl1_sub g1) hs
  by_cases hl : 3/2 - 20/693 ≤ volume.real (fl0 g0) + volume.real (fl1 g1)
  · -- close to −g*: local lemma for −g
    rw [← F_neg g0 g1,
      F_congr (g0 := fun x => -g0 x) (g1 := fun x => -g1 x) (agree0_neg hg.v0) (agree1_neg hg.v1)]
    apply local_bound (measurableSet_Icc.diff (mfl0 hg.m0)) (measurableSet_Icc.diff (mfl1 hg.m1))
      sdiff_subset sdiff_subset
    rw [measureReal_sdiff (fl0_sub g0) (mfl0 hg.m0), measureReal_sdiff (fl1_sub g1) (mfl1 hg.m1),
      Real.volume_real_Icc_of_le zero_le_one, Real.volume_real_Icc_of_le (by norm_num)]
    linarith
  -- far from ±g*: SDP certificate + cell inequality
  push_neg at hs hl
  have hw : (∑ i, (Far221.wv i : ℝ) * xm g0 g1 i) ^ 2 ≤ (Far221.Bnd : ℝ) := by
    rw [lin_identity hg, Bnd_real]
    apply sq_le_sq' <;> linarith
  have h1 := Far221.far_bound_real (xm g0 g1) (xm_bound hg) hw
  have h2 := hcell g0 g1 hg
  linarith

end L221
