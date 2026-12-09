/-
  Far221.DiscUpper — the matching upper bound (stage 4, part 6): the discretised optimal colouring
  has at most n²/616 + 12(n+1) monochromatic ordered solutions; together with the lower bound this
  is the theorem M(n) = n²/616 + O(n).
-/
import Far221.DiscMain

open MeasureTheory Set

noncomputable section

namespace L221

/-! ## F is Lipschitz in L¹ -/

lemma int_abs_le_const {f : ℝ → ℝ} {C a b : ℝ} (hab : a ≤ b) (h : ∀ x, |f x| ≤ C) :
    ∫ x in Icc a b, |f x| ≤ C * (b - a) := by
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc a b) (f := fun x => |f x|)
    (C := C) measure_Icc_lt_top (fun x _ => by rw [Real.norm_eq_abs, abs_abs]; exact h x)
  rw [Real.norm_eq_abs, Real.volume_real_Icc_of_le hab] at this
  exact (le_abs_self _).trans this

lemma A_diff {U U' V V' : ℝ → ℝ} (hU : Good U) (hU' : Good U') (hV : Good V) (hV' : Good V') :
    A U V - A U' V' = A (fun x => U x - U' x) V + A U' (fun x => V x - V' x) := by
  have e1 := A_lin_left hU hU' hV 1 (-1)
  have e2 := A_lin_right hU' hV hV' 1 (-1)
  have f1 : (fun x => U x - U' x) = (fun x => 1 * U x + (-1) * U' x) := by ext x; ring
  have f2 : (fun x => V x - V' x) = (fun x => 1 * V x + (-1) * V' x) := by ext x; ring
  rw [f1, f2, e1, e2]; ring

lemma B_diff {U U' V V' : ℝ → ℝ} (hU : Good U) (hU' : Good U') (hV : Good V) (hV' : Good V') :
    B U V - B U' V' = B (fun x => U x - U' x) V + B U' (fun x => V x - V' x) := by
  have e1 := B_lin_left hU hU' hV 1 (-1)
  have e2 := B_lin_right hU' hV hV' 1 (-1)
  have f1 : (fun x => U x - U' x) = (fun x => 1 * U x + (-1) * U' x) := by ext x; ring
  have f2 : (fun x => V x - V' x) = (fun x => 1 * V x + (-1) * V' x) := by ext x; ring
  rw [f1, f2, e1, e2]; ring

/-- |F(g) − F(h)| ≤ (3/2)‖g0 − h0‖_{L¹[0,1]} + ‖g1 − h1‖_{L¹[0,1/2]} for colourings bounded by 1 -/
theorem F_lip {g0 g1 h0 h1 : ℝ → ℝ} (hg0 : Good g0) (hg1 : Good g1) (hh0 : Good h0) (hh1 : Good h1)
    (b0 : ∀ x, |g0 x| ≤ 1) (b1 : ∀ x, |g1 x| ≤ 1) (c0 : ∀ x, |h0 x| ≤ 1) (c1 : ∀ x, |h1 x| ≤ 1) :
    |F g0 g1 - F h0 h1|
      ≤ 3/2 * (∫ x in Icc (0:ℝ) 1, |g0 x - h0 x|) + ∫ x in Icc (0:ℝ) (1/2), |g1 x - h1 x| := by
  unfold F
  set G : ℝ → ℝ := fun x => g0 x + g1 x with hG
  set H : ℝ → ℝ := fun x => h0 x + h1 x with hH
  have gG : Good G := hg0.add hg1
  have gH : Good H := hh0.add hh1
  have gD : Good (fun x => G x - H x) := gG.sub gH
  have gD0 : Good (fun x => g0 x - h0 x) := hg0.sub hh0
  have gD1 : Good (fun x => g1 x - h1 x) := hg1.sub hh1
  have bG : ∀ x, |G x| ≤ 2 := fun x => by
    show |g0 x + g1 x| ≤ 2
    exact (abs_add_le _ _).trans (by linarith [b0 x, b1 x])
  have bH : ∀ x, |H x| ≤ 2 := fun x => by
    show |h0 x + h1 x| ≤ 2
    exact (abs_add_le _ _).trans (by linarith [c0 x, c1 x])
  have iG : ∫ x in Icc (0:ℝ) (1/2), |G x| ≤ 1 := by
    have := int_abs_le_const (f := G) (a := 0) (b := 1/2) (by norm_num) bG; linarith
  have iH : ∫ x in Icc (0:ℝ) (1/2), |H x| ≤ 1 := by
    have := int_abs_le_const (f := H) (a := 0) (b := 1/2) (by norm_num) bH; linarith
  have ig0 : ∫ x in Icc (0:ℝ) 1, |g0 x| ≤ 1 := by
    have := int_abs_le_const (f := g0) (a := 0) (b := 1) (by norm_num) b0; linarith
  have pdG : 0 ≤ ∫ x in Icc (0:ℝ) (1/2), |G x - H x| := integral_nonneg (fun _ => abs_nonneg _)
  have pd0 : 0 ≤ ∫ x in Icc (0:ℝ) 1, |g0 x - h0 x| := integral_nonneg (fun _ => abs_nonneg _)
  -- the A part
  have hA : |A G G - A H H| ≤ 2 * ∫ x in Icc (0:ℝ) (1/2), |G x - H x| := by
    rw [A_diff gG gH gG gH]
    have a1 := A_abs_le gD gG
    have a2 := A_abs_le gH gD
    have m1 := mul_le_mul_of_nonneg_left iG pdG
    have m2 := mul_le_mul_of_nonneg_right iH pdG
    calc _ ≤ |A (fun x => G x - H x) G| + |A H (fun x => G x - H x)| := abs_add_le _ _
      _ ≤ _ := by linarith
  -- the B part
  have hB : |B G g0 - B H h0|
      ≤ (∫ x in Icc (0:ℝ) (1/2), |G x - H x|) + ∫ x in Icc (0:ℝ) 1, |g0 x - h0 x| := by
    rw [B_diff gG gH hg0 hh0]
    have a1 := B_abs_le gD hg0
    have a2 := B_abs_le gH gD0
    have m1 := mul_le_mul_of_nonneg_left ig0 pdG
    have m2 := mul_le_mul_of_nonneg_right iH pd0
    calc _ ≤ |B (fun x => G x - H x) g0| + |B H (fun x => g0 x - h0 x)| := abs_add_le _ _
      _ ≤ _ := by linarith
  -- ‖ΔG‖ ≤ ‖Δg0‖ + ‖Δg1‖
  have hdG : ∫ x in Icc (0:ℝ) (1/2), |G x - H x|
      ≤ (∫ x in Icc (0:ℝ) 1, |g0 x - h0 x|) + ∫ x in Icc (0:ℝ) (1/2), |g1 x - h1 x| := by
    have i1 : ∫ x in Icc (0:ℝ) (1/2), |G x - H x|
        ≤ ∫ x in Icc (0:ℝ) (1/2), (|g0 x - h0 x| + |g1 x - h1 x|) := by
      apply setIntegral_mono_on (gD.abs'.integrableOn (vol_Icc_ne_top _ _))
        ((gD0.abs'.add gD1.abs').integrableOn (vol_Icc_ne_top _ _)) measurableSet_Icc
      intro x _
      show |(g0 x + g1 x) - (h0 x + h1 x)| ≤ |g0 x - h0 x| + |g1 x - h1 x|
      rw [show (g0 x + g1 x) - (h0 x + h1 x) = (g0 x - h0 x) + (g1 x - h1 x) by ring]
      exact abs_add_le _ _
    rw [integral_add (gD0.abs'.integrableOn (vol_Icc_ne_top _ _))
      (gD1.abs'.integrableOn (vol_Icc_ne_top _ _))] at i1
    have i2 : ∫ x in Icc (0:ℝ) (1/2), |g0 x - h0 x| ≤ ∫ x in Icc (0:ℝ) 1, |g0 x - h0 x| :=
      setIntegral_mono_set (gD0.abs'.integrableOn (vol_Icc_ne_top _ _))
        (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
        (Filter.Eventually.of_forall (fun x hx => Icc_subset_Icc (le_refl (0:ℝ)) (by norm_num : (1:ℝ)/2 ≤ 1) hx))
    linarith
  have key : 1/8 + 1/4 * (A G G + 2 * B G g0) - (1/8 + 1/4 * (A H H + 2 * B H h0))
      = 1/4 * (A G G - A H H) + 1/2 * (B G g0 - B H h0) := by ring
  rw [key]
  have t1 := abs_add_le (1/4 * (A G G - A H H)) (1/2 * (B G g0 - B H h0))
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/4),
    abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at t1
  linarith

/-! ## The step functions are bounded by 1 everywhere -/

lemma gst_abs_le {n : ℕ} (hn : 0 < n) (col : ℕ → Bool) (par : ℕ) (x : ℝ) : |gst n col par x| ≤ 1 := by
  unfold gst
  calc |∑ j ∈ Finset.range (nb n), sg (col (2 * j + 1 + par)) * eb n j x|
      ≤ ∑ j ∈ Finset.range (nb n), |sg (col (2 * j + 1 + par)) * eb n j x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.range (nb n), eb n j x := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [abs_mul, abs_sg, one_mul, abs_of_nonneg (eb_nonneg n j x)]
    _ ≤ 1 := by
        rw [eb_sum hn]
        unfold Set.indicator; split_ifs <;> norm_num

lemma good_gst (n : ℕ) (col : ℕ → Bool) (par : ℕ) : Good (gst n col par) :=
  Good.fsum (Finset.range (nb n)) (fun j => (good_eb n j).const_mul (sg (col (2 * j + 1 + par))))

/-- on [0,1] the step function takes the value of its bucket -/
lemma gst_val {n : ℕ} (hn : 0 < n) (col : ℕ → Bool) (par : ℕ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ∃ j < nb n, s ∈ Icc ((j : ℝ) * hh n) ((j + 1) * hh n) ∧
      gst n col par s = sg (col (2 * j + 1 + par)) := by
  obtain ⟨j0, hj0, h1, h0⟩ := eb_unique hn hs
  refine ⟨j0, Finset.mem_range.mp hj0, ?_, ?_⟩
  · have : s ∈ bk n j0 := by
      unfold eb at h1; by_contra hc; rw [indicator_of_notMem hc] at h1; norm_num at h1
    exact bk_sub n j0 this
  · unfold gst
    rw [Finset.sum_eq_single j0 (fun j hj hne => by rw [h0 j hj hne, mul_zero])
      (fun h => absurd hj0 h), h1, mul_one]

/-! ## The discretised optimal colouring -/

/-- even x: blue (true) iff 8n ≤ 77x ≤ 38n; odd x: blue iff 10n ≤ 77x -/
def colStar (n x : ℕ) : Bool :=
  if x % 2 = 0 then decide (8 * n ≤ 77 * x ∧ 77 * x ≤ 38 * n) else decide (10 * n ≤ 77 * x)

lemma sg_decide (p : Prop) [Decidable p] : sg (decide p) = if p then 1 else -1 := by
  unfold sg; by_cases h : p <;> simp [h]

lemma gs0_eq (t : ℝ) : gs0 t = if 8/77 ≤ t ∧ t ≤ 38/77 then 1 else -1 := by
  split_ifs with h
  · exact gs0_pos h.1 h.2
  · apply gs0_neg; by_contra hc; push_neg at hc; exact h ⟨hc.1, hc.2⟩

lemma gs1_eq {t : ℝ} (ht : t ≤ 1) : gs1 t = if 10/77 ≤ t then 1 else -1 := by
  split_ifs with h
  · exact gs1_pos h ht
  · exact gs1_neg (not_le.mp h)

lemma ind_nonneg (a b s : ℝ) : 0 ≤ (Icc a b).indicator (fun _ => (1:ℝ)) s := by
  unfold Set.indicator; split_ifs <;> norm_num

/-- pointwise error of the even step function -/
lemma colStar_even_pt {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    |gst n (colStar n) 1 s - gs0 s|
      ≤ 2 * ((Icc (8/77 - hh n) (8/77)).indicator (fun _ => (1:ℝ)) s
        + (Icc (38/77 - hh n) (38/77)).indicator (fun _ => (1:ℝ)) s) := by
  obtain ⟨j, _, hsj, hval⟩ := gst_val hn (colStar n) 1 hs
  have hp := hh_pos hn
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := hnR.ne'
  have hhn : hh n * n = 2 := by unfold hh; exact div_mul_cancel₀ _ hn0
  have hst : ((j : ℝ) + 1) * hh n - hh n ≤ s := by
    have e : ((j : ℝ) + 1) * hh n - hh n = j * hh n := by ring
    rw [e]; exact hsj.1
  have hts : s ≤ ((j : ℝ) + 1) * hh n := hsj.2
  set t : ℝ := ((j : ℝ) + 1) * hh n with ht
  have htn : t * n = 2 * j + 2 := by rw [ht, mul_assoc, hhn]; ring
  have hcol : colStar n (2 * j + 1 + 1)
      = decide (8 * n ≤ 77 * (2 * j + 1 + 1) ∧ 77 * (2 * j + 1 + 1) ≤ 38 * n) := by
    unfold colStar; rw [if_pos (by omega)]
  have hiff : (8 * n ≤ 77 * (2 * j + 1 + 1) ∧ 77 * (2 * j + 1 + 1) ≤ 38 * n)
      ↔ ((8/77 : ℝ) ≤ t ∧ t ≤ 38/77) := by
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : ((8 * n : ℕ) : ℝ) ≤ ((77 * (2 * j + 1 + 1) : ℕ) : ℝ) := by exact_mod_cast h1
      have h2' : ((77 * (2 * j + 1 + 1) : ℕ) : ℝ) ≤ ((38 * n : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at h1' h2'
      constructor
      · by_contra hc; push_neg at hc
        have := mul_lt_mul_of_pos_right hc hnR
        rw [htn] at this; linarith
      · by_contra hc; push_neg at hc
        have := mul_lt_mul_of_pos_right hc hnR
        rw [htn] at this; linarith
    · rintro ⟨h1, h2⟩
      have a1 := mul_le_mul_of_nonneg_right h1 hnR.le
      have a2 := mul_le_mul_of_nonneg_right h2 hnR.le
      rw [htn] at a1 a2
      constructor
      · have h' : ((8 * n : ℕ) : ℝ) ≤ ((77 * (2 * j + 1 + 1) : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast h'
      · have h' : ((77 * (2 * j + 1 + 1) : ℕ) : ℝ) ≤ ((38 * n : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast h'
  have hI1 := ind_nonneg (8/77 - hh n) (8/77) s
  have hI2 := ind_nonneg (38/77 - hh n) (38/77) s
  rw [hval, hcol, sg_decide, gs0_eq s]
  by_cases h1 : 8 * n ≤ 77 * (2 * j + 1 + 1) ∧ 77 * (2 * j + 1 + 1) ≤ 38 * n
  · have ht' := hiff.mp h1
    rw [if_pos h1]
    by_cases h2 : 8/77 ≤ s ∧ s ≤ 38/77
    · rw [if_pos h2]; simp only [sub_self, abs_zero]; linarith
    · rw [if_neg h2]
      have hs' : s < 8/77 := by
        by_contra hc; push_neg at hc; exact h2 ⟨hc, hts.trans ht'.2⟩
      rw [indicator_of_mem (show s ∈ Icc (8/77 - hh n) (8/77) from ⟨by linarith [ht'.1], hs'.le⟩)]
      norm_num; linarith
  · have ht' : ¬ ((8/77 : ℝ) ≤ t ∧ t ≤ 38/77) := fun h => h1 (hiff.mpr h)
    rw [if_neg h1]
    by_cases h2 : 8/77 ≤ s ∧ s ≤ 38/77
    · rw [if_pos h2]
      have ht'' : 38/77 < t := by
        by_contra hc; push_neg at hc; exact ht' ⟨h2.1.trans hts, hc⟩
      rw [indicator_of_mem (show s ∈ Icc (38/77 - hh n) (38/77) from ⟨by linarith, h2.2⟩)]
      norm_num; linarith
    · rw [if_neg h2]; simp only [sub_self, abs_zero]; linarith

/-- pointwise error of the odd step function -/
lemma colStar_odd_pt {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : s ∈ Icc (0:ℝ) (1/2)) :
    |gst n (colStar n) 0 s - gs1 s|
      ≤ 2 * (Icc (10/77 - hh n) (10/77 + hh n)).indicator (fun _ => (1:ℝ)) s := by
  have hs1 : s ∈ Icc (0:ℝ) 1 := ⟨hs.1, hs.2.trans (by norm_num)⟩
  obtain ⟨j, _, hsj, hval⟩ := gst_val hn (colStar n) 0 hs1
  have hp := hh_pos hn
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := hnR.ne'
  have hhn : hh n * n = 2 := by unfold hh; exact div_mul_cancel₀ _ hn0
  set m : ℝ := (2 * (j:ℝ) + 1) / n with hm
  have hmn : m * n = 2 * j + 1 := by rw [hm]; exact div_mul_cancel₀ _ hn0
  have hs_lo : m - hh n ≤ s := by
    have hle : (m - hh n) * n ≤ ((j:ℝ) * hh n) * n := by
      have e1 : (m - hh n) * n = 2 * j - 1 := by rw [sub_mul, hmn, hhn]; ring
      have e2 : ((j:ℝ) * hh n) * n = 2 * j := by rw [mul_assoc, hhn]; ring
      rw [e1, e2]; linarith
    have := le_of_mul_le_mul_right hle hnR
    linarith [hsj.1]
  have hs_hi : s ≤ m + hh n := by
    have hle : (((j:ℝ) + 1) * hh n) * n ≤ (m + hh n) * n := by
      have e1 : (m + hh n) * n = 2 * j + 3 := by rw [add_mul, hmn, hhn]; ring
      have e2 : (((j:ℝ) + 1) * hh n) * n = 2 * j + 2 := by rw [mul_assoc, hhn]; ring
      rw [e1, e2]; linarith
    have := le_of_mul_le_mul_right hle hnR
    linarith [hsj.2]
  have hcol : colStar n (2 * j + 1 + 0) = decide (10 * n ≤ 77 * (2 * j + 1 + 0)) := by
    unfold colStar; rw [if_neg (by omega)]
  have hiff : (10 * n ≤ 77 * (2 * j + 1 + 0)) ↔ (10/77 : ℝ) ≤ m := by
    constructor
    · intro h
      have h' : ((10 * n : ℕ) : ℝ) ≤ ((77 * (2 * j + 1 + 0) : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at h'
      by_contra hc; push_neg at hc
      have := mul_lt_mul_of_pos_right hc hnR
      rw [hmn] at this; linarith
    · intro h
      have := mul_le_mul_of_nonneg_right h hnR.le
      rw [hmn] at this
      have h' : ((10 * n : ℕ) : ℝ) ≤ ((77 * (2 * j + 1 + 0) : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast h'
  have hI := ind_nonneg (10/77 - hh n) (10/77 + hh n) s
  rw [hval, hcol, sg_decide, gs1_eq (hs.2.trans (by norm_num))]
  by_cases h1 : 10 * n ≤ 77 * (2 * j + 1 + 0)
  · have hm' := hiff.mp h1
    rw [if_pos h1]
    by_cases h2 : (10/77 : ℝ) ≤ s
    · rw [if_pos h2]; simp only [sub_self, abs_zero]; linarith
    · rw [if_neg h2, indicator_of_mem (show s ∈ Icc (10/77 - hh n) (10/77 + hh n) from
        ⟨by linarith, by linarith⟩)]
      norm_num
  · have hm' : m < 10/77 := by
      by_contra hc; push_neg at hc; exact h1 (hiff.mpr hc)
    rw [if_neg h1]
    by_cases h2 : (10/77 : ℝ) ≤ s
    · rw [if_pos h2, indicator_of_mem (show s ∈ Icc (10/77 - hh n) (10/77 + hh n) from
        ⟨by linarith, by linarith⟩)]
      norm_num
    · rw [if_neg h2]; simp only [sub_self, abs_zero]; linarith

/-! ## L¹ distance to the optimal colouring -/

lemma int_ind_le (S : Set ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∫ x in S, (Icc a b).indicator (fun _ => (1:ℝ)) x ≤ b - a := by
  rw [setIntegral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
    ← Real.volume_real_Icc_of_le hab]
  exact measureReal_mono inter_subset_right (vol_Icc_ne_top a b)

lemma good_ind (a b : ℝ) : Good ((Icc a b).indicator (fun _ => (1:ℝ))) :=
  (good_const 1).indicator measurableSet_Icc

lemma colStar_even_L1 {n : ℕ} (hn : 0 < n) :
    ∫ x in Icc (0:ℝ) 1, |gst n (colStar n) 1 x - gs0 x| ≤ 4 * hh n := by
  have hp := hh_pos hn
  have i1 := int_ind_le (Icc (0:ℝ) 1) (show 8/77 - hh n ≤ 8/77 by linarith)
  have i2 := int_ind_le (Icc (0:ℝ) 1) (show 38/77 - hh n ≤ 38/77 by linarith)
  have g1 := good_ind (8/77 - hh n) (8/77)
  have g2 := good_ind (38/77 - hh n) (38/77)
  calc ∫ x in Icc (0:ℝ) 1, |gst n (colStar n) 1 x - gs0 x|
      ≤ ∫ x in Icc (0:ℝ) 1, 2 * ((Icc (8/77 - hh n) (8/77)).indicator (fun _ => (1:ℝ)) x
          + (Icc (38/77 - hh n) (38/77)).indicator (fun _ => (1:ℝ)) x) := by
        apply setIntegral_mono_on
          (((good_gst n _ 1).sub good_gs0).abs'.integrableOn (vol_Icc_ne_top _ _))
          (((g1.add g2).const_mul 2).integrableOn (vol_Icc_ne_top _ _)) measurableSet_Icc
        intro x hx
        exact colStar_even_pt hn hx
    _ = 2 * ((∫ x in Icc (0:ℝ) 1, (Icc (8/77 - hh n) (8/77)).indicator (fun _ => (1:ℝ)) x)
          + ∫ x in Icc (0:ℝ) 1, (Icc (38/77 - hh n) (38/77)).indicator (fun _ => (1:ℝ)) x) := by
        rw [integral_const_mul, integral_add (g1.integrableOn (vol_Icc_ne_top _ _))
          (g2.integrableOn (vol_Icc_ne_top _ _))]
    _ ≤ 4 * hh n := by linarith

lemma colStar_odd_L1 {n : ℕ} (hn : 0 < n) :
    ∫ x in Icc (0:ℝ) (1/2), |gst n (colStar n) 0 x - gs1 x| ≤ 4 * hh n := by
  have hp := hh_pos hn
  have i1 := int_ind_le (Icc (0:ℝ) (1/2)) (show 10/77 - hh n ≤ 10/77 + hh n by linarith)
  have g1 := good_ind (10/77 - hh n) (10/77 + hh n)
  calc ∫ x in Icc (0:ℝ) (1/2), |gst n (colStar n) 0 x - gs1 x|
      ≤ ∫ x in Icc (0:ℝ) (1/2), 2 * (Icc (10/77 - hh n) (10/77 + hh n)).indicator (fun _ => (1:ℝ)) x := by
        apply setIntegral_mono_on
          (((good_gst n _ 0).sub good_gs1).abs'.integrableOn (vol_Icc_ne_top _ _))
          ((g1.const_mul 2).integrableOn (vol_Icc_ne_top _ _)) measurableSet_Icc
        intro x hx
        exact colStar_odd_pt hn hx
    _ = 2 * ∫ x in Icc (0:ℝ) (1/2), (Icc (10/77 - hh n) (10/77 + hh n)).indicator (fun _ => (1:ℝ)) x := by
        rw [integral_const_mul]
    _ ≤ 4 * hh n := by linarith

theorem F_colStar {n : ℕ} (hn : 0 < n) :
    F (gst n (colStar n) 1) (gst n (colStar n) 0) ≤ 1/154 + 10 * hh n := by
  have h := F_lip (good_gst n (colStar n) 1) (good_gst n (colStar n) 0) good_gs0 good_gs1
    (gst_abs_le hn _ 1) (gst_abs_le hn _ 0) abs_gs0_le abs_gs1_le
  rw [F_opt] at h
  have e0 := colStar_even_L1 hn
  have e1 := colStar_odd_L1 hn
  have := (abs_le.mp h).2
  linarith

/-! ## The upper bound -/

theorem disc_upper_nb {n : ℕ} (hn : 0 < n) :
    (monoTriples n (colStar n) : ℝ) ≤ (n : ℝ) ^ 2 / 616 + 5 * n + 14 * nb n := by
  rw [monoTriples_eq, disc_identity hn (colStar n)]
  have hF := F_colStar hn
  have e1 := abs_le.mp (errA_total hn (fun _ => true))
  have e2 := abs_le.mp (errA_total hn (colStar n))
  have e3 := abs_le.mp (errB_total hn (colStar n))
  have hn4 : (0:ℝ) ≤ (n : ℝ) ^ 2 / 4 := by positivity
  have hm := mul_le_mul_of_nonneg_left hF hn4
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hh' : (n : ℝ) ^ 2 / 4 * (1/154 + 10 * hh n) = (n : ℝ) ^ 2 / 616 + 5 * n := by
    unfold hh; field_simp; ring
  rw [hh'] at hm
  linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

/-- MAIN DISCRETE THEOREM (upper bound): the colouring `colStar n` of {1, …, n} has at most
n²/616 + 12(n+1) monochromatic ordered solutions (x, y, z) of 2x + 2y = z. -/
theorem disc_upper (n : ℕ) : (monoTriples n (colStar n) : ℝ) ≤ (n : ℝ) ^ 2 / 616 + 12 * (n + 1) := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    have : monoTriples 0 (colStar 0) = 0 := by simp [monoTriples]
    rw [this]; norm_num
  · have h := disc_upper_nb hn
    have hnb : (14 * nb n : ℝ) ≤ 7 * (n + 1) := by
      have : 14 * nb n ≤ 7 * (n + 1) := by unfold nb; omega
      exact_mod_cast this
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith

/-- M(n) = n²/616 + O(n): every 2-colouring of {1, …, n} has at least n²/616 − 7(n+1)
monochromatic ordered solutions of 2x + 2y = z, and some 2-colouring has at most n²/616 + 12(n+1). -/
theorem mono_2x2y_z (n : ℕ) :
    (∀ col : ℕ → Bool, (n : ℝ) ^ 2 / 616 - 7 * (n + 1) ≤ (monoTriples n col : ℝ)) ∧
    (∃ col : ℕ → Bool, (monoTriples n col : ℝ) ≤ (n : ℝ) ^ 2 / 616 + 12 * (n + 1)) :=
  ⟨disc_lower n, ⟨colStar n, disc_upper n⟩⟩

end L221
