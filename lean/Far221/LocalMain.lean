/-
  Far221.LocalMain — THE LOCAL LEMMA:
  if a colouring differs from the optimal one on a set of total measure ≤ 20/693,
  then F does not decrease.
-/
import Far221.LocalQuad

open MeasureTheory Set

noncomputable section

namespace L221

/-! ## Boundedness / integrability of h0, h1 -/

lemma measurable_h0 : Measurable h0 := by
  unfold h0
  exact (good_gs0.meas.neg).mul ((continuous_hA.measurable.indicator measurableSet_Icc).add
    continuous_psiE.measurable)

lemma measurable_h1 : Measurable h1 := by
  unfold h1; exact (good_gs1.meas.neg).mul continuous_hA.measurable

lemma h0_bdd {x : ℝ} (h0x : 0 ≤ x) (h1x : x ≤ 1) : |h0 x| ≤ 1 := by
  rw [abs_le]
  rcases le_or_gt x (1/154) with c1 | c1
  · rw [h0_p1 h0x c1]; constructor <;> linarith
  rcases le_or_gt x (4/77) with c2 | c2
  · rw [h0_p2 c1.le c2]; constructor <;> linarith
  rcases lt_or_ge x (8/77) with c3 | c3
  · rw [h0_p3 c2.le c3]; constructor <;> linarith
  rcases le_or_gt x (16/77) with c4 | c4
  · rw [h0_p4 c3 c4]; constructor <;> linarith
  rcases le_or_gt x (19/77) with c5 | c5
  · rw [h0_p5 c4.le c5]; constructor <;> linarith
  rcases le_or_gt x (20/77) with c6 | c6
  · rw [h0_p6 c5.le c6]; constructor <;> linarith
  rcases le_or_gt x (57/154) with c7 | c7
  · rw [h0_p7 c6.le c7]; constructor <;> linarith
  rcases le_or_gt x (61/154) with c8 | c8
  · rw [h0_p8 c7.le c8]; constructor <;> linarith
  rcases le_or_gt x (38/77) with c9 | c9
  · rw [h0_p9 c8.le c9]; constructor <;> linarith
  rcases le_or_gt x (1/2) with c10 | c10
  · rw [h0_p10 c9 c10]; constructor <;> linarith
  rcases le_or_gt x (76/77) with c11 | c11
  · rw [h0_p11 c10 c11]; constructor <;> linarith
  · rw [h0_p12 c11.le h1x]; constructor <;> linarith

lemma h1_bdd {x : ℝ} (h0x : 0 ≤ x) (h1x : x ≤ 1/2) : |h1 x| ≤ 1 := by
  rw [abs_le]
  rcases le_or_gt x (1/154) with c1 | c1
  · rw [h1_p1 h0x c1]; constructor <;> linarith
  rcases le_or_gt x (4/77) with c2 | c2
  · rw [h1_p2 c1.le c2]; constructor <;> linarith
  rcases lt_or_ge x (10/77) with c3 | c3
  · rw [h1_p3 c2.le c3]; constructor <;> linarith
  rcases le_or_gt x (19/77) with c4 | c4
  · rw [h1_p4 c3 c4]; constructor <;> linarith
  rcases le_or_gt x (57/154) with c5 | c5
  · rw [h1_p5 c4.le c5]; constructor <;> linarith
  rcases le_or_gt x (61/154) with c6 | c6
  · rw [h1_p6 c5.le c6]; constructor <;> linarith
  · rw [h1_p7 c6.le h1x]; constructor <;> linarith

lemma int_h0 {S : Set ℝ} (hS : S ⊆ Icc 0 1) : IntegrableOn h0 S := by
  have : IntegrableOn h0 (Icc (0:ℝ) 1) := by
    apply Measure.integrableOn_of_bounded (M := 1) (by simp) measurable_h0.aestronglyMeasurable
    exact ae_restrict_of_forall_mem measurableSet_Icc (fun x hx => by
      simpa [Real.norm_eq_abs] using h0_bdd hx.1 hx.2)
  exact this.mono_set hS

lemma int_h1 {S : Set ℝ} (hS : S ⊆ Icc 0 (1/2)) : IntegrableOn h1 S := by
  have : IntegrableOn h1 (Icc (0:ℝ) (1/2)) := by
    apply Measure.integrableOn_of_bounded (M := 1) (by simp) measurable_h1.aestronglyMeasurable
    exact ae_restrict_of_forall_mem measurableSet_Icc (fun x hx => by
      simpa [Real.norm_eq_abs] using h1_bdd hx.1 hx.2)
  exact this.mono_set hS

lemma abs_gs0_le (x : ℝ) : |gs0 x| ≤ 1 := by
  unfold gs0 I; by_cases h : x ∈ Icc (8/77 : ℝ) (38/77) <;> simp [h] <;> norm_num
lemma abs_gs1_le (x : ℝ) : |gs1 x| ≤ 1 := by
  unfold gs1 I; by_cases h : x ∈ Icc (10/77 : ℝ) 1 <;> simp [h] <;> norm_num

/-! ## Integrals of g* over sets where it is constant -/

lemma int_const_on {g : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S) (c : ℝ) (hc : ∀ x ∈ S, g x = c) :
    ∫ x in S, g x = c * volume.real S := by
  rw [setIntegral_congr_fun hS hc, setIntegral_const, smul_eq_mul, mul_comm]

/-! ## Sum of absolute values -/

lemma int_abs_add_le {f g : ℝ → ℝ} {D : Set ℝ} (hf : IntegrableOn f D) (hg : IntegrableOn g D) :
    ∫ x in D, |f x + g x| ≤ (∫ x in D, |f x|) + ∫ x in D, |g x| := by
  rw [← integral_add hf.abs hg.abs]
  exact integral_mono (hf.add hg).abs (hf.abs.add hg.abs) (fun x => abs_add_le _ _)

/-! ## Two algebraic facts -/

lemma alg_q (aL aR cL cR bL bR : ℝ) (haL : 0 ≤ aL) (haR : 0 ≤ aR) (hcL : 0 ≤ cL) (hcR : 0 ≤ cR)
    (hbL : 0 ≤ bL) (hbR : 0 ≤ bR) :
    0 ≤ (-aL + aR + (-bL + bR)) ^ 2 + 2 * ((-aL + aR + (-bL + bR)) * (cL - cR))
      + 5 * aL ^ 2 / 2 + 5 * aR ^ 2 / 2 + 5 * cL ^ 2 / 2 + 20/17 * cR ^ 2 / 2
      + 4 * bL ^ 2 / 2 + 4 * bR ^ 2 / 2 := by
  set a := -aL + aR with ha
  set b := -bL + bR with hb
  set c := cL - cR with hc
  have q1 : 5/2 * a ^ 2 ≤ 5 * aL ^ 2 / 2 + 5 * aR ^ 2 / 2 := by
    rw [ha]; nlinarith [mul_nonneg haL haR]
  have q2 : 10/17 * c ^ 2 ≤ 5 * cL ^ 2 / 2 + 20/17 * cR ^ 2 / 2 := by
    rw [hc]; nlinarith [mul_nonneg hcL hcR, sq_nonneg cL]
  have q3 : 2 * b ^ 2 ≤ 4 * bL ^ 2 / 2 + 4 * bR ^ 2 / 2 := by
    rw [hb]; nlinarith [mul_nonneg hbL hbR]
  have q4 : 0 ≤ 5/2 * a ^ 2 + 2 * b ^ 2 + 10/17 * c ^ 2 + (a + b) ^ 2 + 2 * ((a + b) * c) := by
    nlinarith [sq_nonneg (c + 17/10 * (a + b)), sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]
  linarith

lemma alg_far (mN mF : ℝ) (h0 : 0 ≤ mN) (h1 : 0 ≤ mF) (h : mN + mF ≤ 20/693) :
    0 ≤ 40/231 * mF - 6 * (mN * mF) - 3 * (mF * mF) := by
  nlinarith [mul_nonneg h1 (show 0 ≤ 40/231 - 6 * mN - 3 * mF by linarith)]

/-! ## The local lemma -/

set_option maxHeartbeats 4000000 in

theorem local_lemma {σ0 σ1 : Set ℝ} (h0m : MeasurableSet σ0) (h1m : MeasurableSet σ1)
    (hs0 : σ0 ⊆ Icc 0 1) (hs1 : σ1 ⊆ Icc 0 (1/2))
    (hsmall : volume.real σ0 + volume.real σ1 ≤ 20/693) :
    F gs0 gs1 ≤ F (g0f σ0) (g1f σ1) := by
  rw [expansion h0m h1m hs0 hs1, Q_split h0m h1m]
  -- finiteness
  have f0 : volume σ0 ≠ ⊤ := measure_ne_top_of_subset hs0 (by simp)
  have f1 : volume σ1 ≠ ⊤ := measure_ne_top_of_subset hs1 (by simp)
  ------------------------------------------------------------------ the sets
  set SaL := σ0 ∩ Za ∩ Iio (24/231 : ℝ) with hSaL
  set SaR := (σ0 ∩ Za) \ Iio (24/231 : ℝ) with hSaR
  set ScL := σ0 ∩ Zc ∩ Iic (114/231 : ℝ) with hScL
  set ScR := (σ0 ∩ Zc) \ Iic (114/231 : ℝ) with hScR
  set SbL := σ1 ∩ Zb ∩ Iio (30/231 : ℝ) with hSbL
  set SbR := (σ1 ∩ Zb) \ Iio (30/231 : ℝ) with hSbR
  set S0F := σ0 \ (Za ∪ Zc) with hS0F
  set S1F := σ1 \ (Zb ∪ Zd) with hS1F
  have mSaL : MeasurableSet SaL := (h0m.inter mZa).inter measurableSet_Iio
  have mSaR : MeasurableSet SaR := (h0m.inter mZa).diff measurableSet_Iio
  have mScL : MeasurableSet ScL := (h0m.inter mZc).inter measurableSet_Iic
  have mScR : MeasurableSet ScR := (h0m.inter mZc).diff measurableSet_Iic
  have mSbL : MeasurableSet SbL := (h1m.inter mZb).inter measurableSet_Iio
  have mSbR : MeasurableSet SbR := (h1m.inter mZb).diff measurableSet_Iio
  have mS0F : MeasurableSet S0F := h0m.diff (mZa.union mZc)
  have mS1F : MeasurableSet S1F := h1m.diff (mZb.union mZd)
  -- membership facts
  have inZa : ∀ x ∈ Za, 16/231 ≤ x ∧ x ≤ 32/231 := fun x hx => hx
  have inZc : ∀ x ∈ Zc, 104/231 ≤ x ∧ x ≤ 148/231 := fun x hx => hx
  have inZb : ∀ x ∈ Zb, 18/231 ≤ x ∧ x ≤ 42/231 := fun x hx => hx
  have inZd : ∀ x ∈ Zd, 207/462 ≤ x ∧ x ≤ 1/2 := fun x hx => hx
  ------------------------------------------------------------------ integrals of h0 over σ0
  have i0 := int_h0 hs0
  have sp0 : ∫ x in σ0, h0 x = (∫ x in SaL, h0 x) + (∫ x in SaR, h0 x) + (∫ x in ScL, h0 x)
      + (∫ x in ScR, h0 x) + ∫ x in S0F, h0 x := by
    have e1 := integral_inter_add_sdiff (μ := volume) mZa i0
    have e2 := integral_inter_add_sdiff (μ := volume) mZc (i0.mono_set (sdiff_subset (t := Za)))
    have e3 := integral_inter_add_sdiff (μ := volume) (measurableSet_Iio (a := (24/231 : ℝ)))
      (i0.mono_set (inter_subset_left (t := Za)))
    have hz : (σ0 \ Za) ∩ Zc = σ0 ∩ Zc := by
      ext x; simp only [mem_inter_iff, mem_sdiff]
      constructor
      · rintro ⟨⟨h, _⟩, hc⟩; exact ⟨h, hc⟩
      · rintro ⟨h, hc⟩; refine ⟨⟨h, fun ha => ?_⟩, hc⟩
        linarith [(inZa x ha).2, (inZc x hc).1]
    have e4 := integral_inter_add_sdiff (μ := volume) (measurableSet_Iic (a := (114/231 : ℝ)))
      (i0.mono_set (inter_subset_left (t := Zc)))
    rw [hz, sdiff_sdiff, ← hS0F] at e2
    rw [← hSaL, ← hSaR] at e3
    rw [← hScL, ← hScR] at e4
    linarith [e1, e2, e3, e4]
  have vsp0 : volume.real σ0 = volume.real SaL + volume.real SaR + volume.real ScL
      + volume.real ScR + volume.real S0F := by
    have e1 := measureReal_inter_add_sdiff (μ := volume) mZa f0
    have e2 := measureReal_inter_add_sdiff (μ := volume) (s := σ0 \ Za) mZc
      (measure_ne_top_of_subset sdiff_subset f0)
    have e3 := measureReal_inter_add_sdiff (μ := volume) (s := σ0 ∩ Za) (measurableSet_Iio (a := (24/231 : ℝ)))
      (measure_ne_top_of_subset inter_subset_left f0)
    have hz : (σ0 \ Za) ∩ Zc = σ0 ∩ Zc := by
      ext x; simp only [mem_inter_iff, mem_sdiff]
      constructor
      · rintro ⟨⟨h, _⟩, hc⟩; exact ⟨h, hc⟩
      · rintro ⟨h, hc⟩; refine ⟨⟨h, fun ha => ?_⟩, hc⟩
        linarith [(inZa x ha).2, (inZc x hc).1]
    have e4 := measureReal_inter_add_sdiff (μ := volume) (s := σ0 ∩ Zc) (measurableSet_Iic (a := (114/231 : ℝ)))
      (measure_ne_top_of_subset inter_subset_left f0)
    rw [hz, sdiff_sdiff, ← hS0F] at e2
    rw [← hSaL, ← hSaR] at e3
    rw [← hScL, ← hScR] at e4
    linarith [e1, e2, e3, e4]
  ------------------------------------------------------------------ integrals of h1 over σ1
  have i1 := int_h1 hs1
  have sp1 : ∫ x in σ1, h1 x = (∫ x in SbL, h1 x) + (∫ x in SbR, h1 x) + (∫ x in σ1 ∩ Zd, h1 x)
      + ∫ x in S1F, h1 x := by
    have e1 := integral_inter_add_sdiff (μ := volume) mZb i1
    have e2 := integral_inter_add_sdiff (μ := volume) mZd (i1.mono_set (sdiff_subset (t := Zb)))
    have e3 := integral_inter_add_sdiff (μ := volume) (measurableSet_Iio (a := (30/231 : ℝ)))
      (i1.mono_set (inter_subset_left (t := Zb)))
    have hz : (σ1 \ Zb) ∩ Zd = σ1 ∩ Zd := by
      ext x; simp only [mem_inter_iff, mem_sdiff]
      constructor
      · rintro ⟨⟨h, _⟩, hd⟩; exact ⟨h, hd⟩
      · rintro ⟨h, hd⟩; refine ⟨⟨h, fun hb => ?_⟩, hd⟩
        linarith [(inZb x hb).2, (inZd x hd).1]
    rw [hz, sdiff_sdiff, ← hS1F] at e2
    rw [← hSbL, ← hSbR] at e3
    linarith [e1, e2, e3]
  have vsp1 : volume.real σ1 = volume.real SbL + volume.real SbR + volume.real (σ1 ∩ Zd)
      + volume.real S1F := by
    have e1 := measureReal_inter_add_sdiff (μ := volume) mZb f1
    have e2 := measureReal_inter_add_sdiff (μ := volume) (s := σ1 \ Zb) mZd
      (measure_ne_top_of_subset sdiff_subset f1)
    have e3 := measureReal_inter_add_sdiff (μ := volume) (s := σ1 ∩ Zb) (measurableSet_Iio (a := (30/231 : ℝ)))
      (measure_ne_top_of_subset inter_subset_left f1)
    have hz : (σ1 \ Zb) ∩ Zd = σ1 ∩ Zd := by
      ext x; simp only [mem_inter_iff, mem_sdiff]
      constructor
      · rintro ⟨⟨h, _⟩, hd⟩; exact ⟨h, hd⟩
      · rintro ⟨h, hd⟩; refine ⟨⟨h, fun hb => ?_⟩, hd⟩
        linarith [(inZb x hb).2, (inZd x hd).1]
    rw [hz, sdiff_sdiff, ← hS1F] at e2
    rw [← hSbL, ← hSbR] at e3
    linarith [e1, e2, e3]
  ------------------------------------------------------------------ membership facts for pieces
  have sub0 : ∀ {x}, x ∈ σ0 → 0 ≤ x ∧ x ≤ 1 := fun hx => hs0 hx
  have sub1 : ∀ {x}, x ∈ σ1 → 0 ≤ x ∧ x ≤ 1/2 := fun hx => hs1 hx
  have pSaL : ∀ x ∈ SaL, 16/231 ≤ x ∧ x < 24/231 := fun x hx => ⟨(inZa x hx.1.2).1, hx.2⟩
  have pSaR : ∀ x ∈ SaR, 24/231 ≤ x ∧ x ≤ 32/231 := fun x hx => ⟨not_lt.mp hx.2, (inZa x hx.1.2).2⟩
  have pScL : ∀ x ∈ ScL, 104/231 ≤ x ∧ x ≤ 114/231 := fun x hx => ⟨(inZc x hx.1.2).1, hx.2⟩
  have pScR : ∀ x ∈ ScR, 114/231 < x ∧ x ≤ 148/231 := fun x hx => ⟨not_le.mp hx.2, (inZc x hx.1.2).2⟩
  have pSbL : ∀ x ∈ SbL, 18/231 ≤ x ∧ x < 30/231 := fun x hx => ⟨(inZb x hx.1.2).1, hx.2⟩
  have pSbR : ∀ x ∈ SbR, 30/231 ≤ x ∧ x ≤ 42/231 := fun x hx => ⟨not_lt.mp hx.2, (inZb x hx.1.2).2⟩
  have u0SaL : SaL ⊆ Icc 0 1 := fun x hx => hs0 hx.1.1
  have u0SaR : SaR ⊆ Icc 0 1 := fun x hx => hs0 hx.1.1
  have u0ScL : ScL ⊆ Icc 0 1 := fun x hx => hs0 hx.1.1
  have u0ScR : ScR ⊆ Icc 0 1 := fun x hx => hs0 hx.1.1
  have u1SbL : SbL ⊆ Icc 0 (1/2) := fun x hx => hs1 hx.1.1
  have u1SbR : SbR ⊆ Icc 0 (1/2) := fun x hx => hs1 hx.1.1
  have u1Sd : σ1 ∩ Zd ⊆ Icc 0 (1/2) := fun x hx => hs1 hx.1
  ------------------------------------------------------------------ zone integrals (bathtub)
  have bAL : 5 * (volume.real SaL) ^ 2 / 2 ≤ ∫ x in SaL, h0 x :=
    zone_left mSaL (β := 24/231) (ρ := 8/231) (by norm_num)
      (fun x hx => ⟨by linarith [(pSaL x hx).1], (pSaL x hx).2.le⟩) (int_h0 u0SaL)
      (fun x hx => h0_za_left (pSaL x hx).1 (pSaL x hx).2)
  have bAR : 5 * (volume.real SaR) ^ 2 / 2 ≤ ∫ x in SaR, h0 x :=
    zone_right mSaR (β := 24/231) (ρ := 8/231) (by norm_num)
      (fun x hx => ⟨(pSaR x hx).1, by linarith [(pSaR x hx).2]⟩) (int_h0 u0SaR)
      (fun x hx => h0_za_right (pSaR x hx).1 (pSaR x hx).2)
  have bCL : 5 * (volume.real ScL) ^ 2 / 2 ≤ ∫ x in ScL, h0 x :=
    zone_left mScL (β := 114/231) (ρ := 10/231) (by norm_num)
      (fun x hx => ⟨by linarith [(pScL x hx).1], (pScL x hx).2⟩) (int_h0 u0ScL)
      (fun x hx => h0_zc_left (pScL x hx).1 (pScL x hx).2)
  have bCR : 20/17 * (volume.real ScR) ^ 2 / 2 ≤ ∫ x in ScR, h0 x :=
    zone_right mScR (β := 114/231) (ρ := 34/231) (by norm_num)
      (fun x hx => ⟨(pScR x hx).1.le, by linarith [(pScR x hx).2]⟩) (int_h0 u0ScR)
      (fun x hx => h0_zc_right (pScR x hx).1 (pScR x hx).2)
  have bBL : 4 * (volume.real SbL) ^ 2 / 2 ≤ ∫ x in SbL, h1 x :=
    zone_left mSbL (β := 30/231) (ρ := 12/231) (by norm_num)
      (fun x hx => ⟨by linarith [(pSbL x hx).1], (pSbL x hx).2.le⟩) (int_h1 u1SbL)
      (fun x hx => h1_zb_left (pSbL x hx).1 (pSbL x hx).2)
  have bBR : 4 * (volume.real SbR) ^ 2 / 2 ≤ ∫ x in SbR, h1 x :=
    zone_right mSbR (β := 30/231) (ρ := 12/231) (by norm_num)
      (fun x hx => ⟨(pSbR x hx).1, by linarith [(pSbR x hx).2]⟩) (int_h1 u1SbR)
      (fun x hx => h1_zb_right (pSbR x hx).1 (pSbR x hx).2)
  have bD : 4 * (volume.real (σ1 ∩ Zd)) ^ 2 / 2 ≤ ∫ x in σ1 ∩ Zd, h1 x :=
    zone_left (h1m.inter mZd) (β := 1/2) (ρ := 12/231) (by norm_num)
      (fun x hx => ⟨by linarith [(inZd x hx.2).1], (inZd x hx.2).2⟩) (int_h1 u1Sd)
      (fun x hx => h1_zd (inZd x hx.2).1 (inZd x hx.2).2)
  ------------------------------------------------------------------ far integrals
  have bF0 : 40/231 * volume.real S0F ≤ ∫ x in S0F, h0 x := by
    have hfin : volume S0F ≠ ⊤ := measure_ne_top_of_subset sdiff_subset f0
    have := setIntegral_mono_on (integrableOn_const (C := (40/231 : ℝ)) hfin)
      (int_h0 (fun x hx => hs0 hx.1)) mS0F (fun x hx => by
        obtain ⟨hx0, hxn⟩ := hx
        have ha : x ∉ Za := fun h => hxn (Or.inl h)
        have hc : x ∉ Zc := fun h => hxn (Or.inr h)
        have hx01 := sub0 hx0
        apply h0_far hx01.1 hx01.2
        · by_contra hh; push_neg at hh; exact ha ⟨hh.1, hh.2⟩
        · by_contra hh; push_neg at hh; exact hc ⟨hh.1, hh.2⟩)
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at this
  have bF1 : 40/231 * volume.real S1F ≤ ∫ x in S1F, h1 x := by
    have hfin : volume S1F ≠ ⊤ := measure_ne_top_of_subset sdiff_subset f1
    have := setIntegral_mono_on (integrableOn_const (C := (40/231 : ℝ)) hfin)
      (int_h1 (fun x hx => hs1 hx.1)) mS1F (fun x hx => by
        obtain ⟨hx0, hxn⟩ := hx
        have hb : x ∉ Zb := fun h => hxn (Or.inl h)
        have hd : x ∉ Zd := fun h => hxn (Or.inr h)
        have hx01 := sub1 hx0
        apply h1_far hx01.1 hx01.2
        · by_contra hh; push_neg at hh; exact hb ⟨hh.1, hh.2⟩
        · by_contra hh; push_neg at hh; exact hd ⟨hh, hx01.2⟩)
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at this
  ------------------------------------------------------------------ the zone sums U
  have fZa : volume (σ0 ∩ Za) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left f0
  have fZc : volume (σ0 ∩ Zc) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left f0
  have fZb : volume (σ1 ∩ Zb) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left f1
  have hUa : ∫ s in Icc (0:ℝ) (1/2), ua σ0 s = -volume.real SaL + volume.real SaR := by
    unfold ua
    rw [setIntegral_indicator (h0m.inter mZa)]
    have hset : Icc (0:ℝ) (1/2) ∩ (σ0 ∩ Za) = σ0 ∩ Za := by
      apply inter_eq_right.mpr; intro x hx
      exact ⟨by linarith [(inZa x hx.2).1], by linarith [(inZa x hx.2).2]⟩
    rw [hset]
    have e := integral_inter_add_sdiff (μ := volume) (measurableSet_Iio (a := (24/231 : ℝ)))
      (good_gs0.integrableOn fZa)
    rw [← hSaL, ← hSaR] at e
    rw [← e, int_const_on mSaL (-1) (fun x hx => gs0_neg (Or.inl (by linarith [(pSaL x hx).2]))),
      int_const_on mSaR 1 (fun x hx => gs0_pos (by linarith [(pSaR x hx).1]) (by linarith [(pSaR x hx).2]))]
    ring
  have hUb : ∫ s in Icc (0:ℝ) (1/2), ub σ1 s = -volume.real SbL + volume.real SbR := by
    unfold ub
    rw [setIntegral_indicator (h1m.inter mZb)]
    have hset : Icc (0:ℝ) (1/2) ∩ (σ1 ∩ Zb) = σ1 ∩ Zb := by
      apply inter_eq_right.mpr; intro x hx
      exact ⟨by linarith [(inZb x hx.2).1], by linarith [(inZb x hx.2).2]⟩
    rw [hset]
    have e := integral_inter_add_sdiff (μ := volume) (measurableSet_Iio (a := (30/231 : ℝ)))
      (good_gs1.integrableOn fZb)
    rw [← hSbL, ← hSbR] at e
    rw [← e, int_const_on mSbL (-1) (fun x hx => gs1_neg (by linarith [(pSbL x hx).2])),
      int_const_on mSbR 1 (fun x hx => gs1_pos (by linarith [(pSbR x hx).1]) (by linarith [(pSbR x hx).2]))]
    ring
  have hUc : ∫ t in Icc (0:ℝ) 1, uc σ0 t = volume.real ScL - volume.real ScR := by
    unfold uc
    rw [setIntegral_indicator (h0m.inter mZc)]
    have hset : Icc (0:ℝ) 1 ∩ (σ0 ∩ Zc) = σ0 ∩ Zc := by
      apply inter_eq_right.mpr; intro x hx
      exact ⟨by linarith [(inZc x hx.2).1], by linarith [(inZc x hx.2).2]⟩
    rw [hset]
    have e := integral_inter_add_sdiff (μ := volume) (measurableSet_Iic (a := (114/231 : ℝ)))
      (good_gs0.integrableOn fZc)
    rw [← hScL, ← hScR] at e
    rw [← e, int_const_on mScL 1 (fun x hx => gs0_pos (by linarith [(pScL x hx).1]) (by linarith [(pScL x hx).2])),
      int_const_on mScR (-1) (fun x hx => gs0_neg (Or.inr (by linarith [(pScR x hx).1])))]
    ring
  ------------------------------------------------------------------ L¹ bounds
  have vZa : volume.real (σ0 ∩ Za) = volume.real SaL + volume.real SaR :=
    (measureReal_inter_add_sdiff (μ := volume) (measurableSet_Iio (a := (24/231 : ℝ))) fZa).symm
  have vZc : volume.real (σ0 ∩ Zc) = volume.real ScL + volume.real ScR :=
    (measureReal_inter_add_sdiff (μ := volume) (measurableSet_Iic (a := (114/231 : ℝ))) fZc).symm
  have vZb : volume.real (σ1 ∩ Zb) = volume.real SbL + volume.real SbR :=
    (measureReal_inter_add_sdiff (μ := volume) (measurableSet_Iio (a := (30/231 : ℝ))) fZb).symm
  have fZd : volume (σ1 ∩ Zd) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left f1
  have fS0F : volume S0F ≠ ⊤ := measure_ne_top_of_subset sdiff_subset f0
  have fS1F : volume S1F ≠ ⊤ := measure_ne_top_of_subset sdiff_subset f1
  set mN := volume.real (σ0 ∩ Za) + volume.real (σ0 ∩ Zc) + volume.real (σ1 ∩ Zb)
    + volume.real (σ1 ∩ Zd) with hmN
  set mF := volume.real S0F + volume.real S1F with hmF
  have ga := good_ua h0m h1m; have gc := good_uc h0m h1m
  have gb := good_ub h0m h1m; have gd := good_ud h0m h1m
  have g0F := good_u0F h0m h1m; have g1F := good_u1F h0m h1m
  have fI : volume (Icc (0:ℝ) (1/2)) ≠ ⊤ := by simp
  have fI1 : volume (Icc (0:ℝ) 1) ≠ ⊤ := by simp
  have nn : ∀ (D : Set ℝ) (f : ℝ → ℝ), 0 ≤ ∫ x in D, |f x| := fun D f =>
    integral_nonneg (fun x => abs_nonneg _)
  -- pieces on [0,1/2]
  have la : ∫ x in Icc (0:ℝ) (1/2), |ua σ0 x| ≤ volume.real (σ0 ∩ Za) :=
    l1_indicator_le good_gs0 abs_gs0_le (h0m.inter mZa) fZa measurableSet_Icc
  have lc : ∫ x in Icc (0:ℝ) (1/2), |uc σ0 x| ≤ volume.real (σ0 ∩ Zc) :=
    l1_indicator_le good_gs0 abs_gs0_le (h0m.inter mZc) fZc measurableSet_Icc
  have lb : ∫ x in Icc (0:ℝ) (1/2), |ub σ1 x| ≤ volume.real (σ1 ∩ Zb) :=
    l1_indicator_le good_gs1 abs_gs1_le (h1m.inter mZb) fZb measurableSet_Icc
  have ld : ∫ x in Icc (0:ℝ) (1/2), |ud σ1 x| ≤ volume.real (σ1 ∩ Zd) :=
    l1_indicator_le good_gs1 abs_gs1_le (h1m.inter mZd) fZd measurableSet_Icc
  have l0F : ∫ x in Icc (0:ℝ) (1/2), |u0F σ0 x| ≤ volume.real S0F :=
    l1_indicator_le good_gs0 abs_gs0_le mS0F fS0F measurableSet_Icc
  have l1F : ∫ x in Icc (0:ℝ) (1/2), |u1F σ1 x| ≤ volume.real S1F :=
    l1_indicator_le good_gs1 abs_gs1_le mS1F fS1F measurableSet_Icc
  -- pieces on [0,1]
  have la1 : ∫ x in Icc (0:ℝ) 1, |ua σ0 x| ≤ volume.real (σ0 ∩ Za) :=
    l1_indicator_le good_gs0 abs_gs0_le (h0m.inter mZa) fZa measurableSet_Icc
  have lc1 : ∫ x in Icc (0:ℝ) 1, |uc σ0 x| ≤ volume.real (σ0 ∩ Zc) :=
    l1_indicator_le good_gs0 abs_gs0_le (h0m.inter mZc) fZc measurableSet_Icc
  have l0F1 : ∫ x in Icc (0:ℝ) 1, |u0F σ0 x| ≤ volume.real S0F :=
    l1_indicator_le good_gs0 abs_gs0_le mS0F fS0F measurableSet_Icc
  -- sums
  have s1 : ∫ x in Icc (0:ℝ) (1/2), |ua σ0 x + uc σ0 x|
      ≤ (∫ x in Icc (0:ℝ) (1/2), |ua σ0 x|) + ∫ x in Icc (0:ℝ) (1/2), |uc σ0 x| :=
    int_abs_add_le (ga.integrableOn fI) (gc.integrableOn fI)
  have s2 : ∫ x in Icc (0:ℝ) (1/2), |ua σ0 x + uc σ0 x + ub σ1 x|
      ≤ (∫ x in Icc (0:ℝ) (1/2), |ua σ0 x + uc σ0 x|) + ∫ x in Icc (0:ℝ) (1/2), |ub σ1 x| :=
    int_abs_add_le ((ga.add gc).integrableOn fI) (gb.integrableOn fI)
  have s3 : ∫ x in Icc (0:ℝ) (1/2), |ua σ0 x + uc σ0 x + ub σ1 x + ud σ1 x|
      ≤ (∫ x in Icc (0:ℝ) (1/2), |ua σ0 x + uc σ0 x + ub σ1 x|) + ∫ x in Icc (0:ℝ) (1/2), |ud σ1 x| :=
    int_abs_add_le (((ga.add gc).add gb).integrableOn fI) (gd.integrableOn fI)
  have s4 : ∫ x in Icc (0:ℝ) (1/2), |u0F σ0 x + u1F σ1 x|
      ≤ (∫ x in Icc (0:ℝ) (1/2), |u0F σ0 x|) + ∫ x in Icc (0:ℝ) (1/2), |u1F σ1 x| :=
    int_abs_add_le (g0F.integrableOn fI) (g1F.integrableOn fI)
  have s5 : ∫ x in Icc (0:ℝ) 1, |ua σ0 x + uc σ0 x|
      ≤ (∫ x in Icc (0:ℝ) 1, |ua σ0 x|) + ∫ x in Icc (0:ℝ) 1, |uc σ0 x| :=
    int_abs_add_le (ga.integrableOn fI1) (gc.integrableOn fI1)
  have vpos : ∀ S : Set ℝ, 0 ≤ volume.real S := fun S => measureReal_nonneg
  have lUN : ∫ x in Icc (0:ℝ) (1/2), |UN σ0 σ1 x| ≤ mN := by
    show ∫ x in Icc (0:ℝ) (1/2), |ua σ0 x + uc σ0 x + ub σ1 x + ud σ1 x| ≤ mN
    linarith
  have lUF : ∫ x in Icc (0:ℝ) (1/2), |UF σ0 σ1 x| ≤ mF := by
    show ∫ x in Icc (0:ℝ) (1/2), |u0F σ0 x + u1F σ1 x| ≤ mF
    linarith
  have lu0N : ∫ x in Icc (0:ℝ) 1, |u0N σ0 x| ≤ mN := by
    show ∫ x in Icc (0:ℝ) 1, |ua σ0 x + uc σ0 x| ≤ mN
    linarith [vpos (σ1 ∩ Zb), vpos (σ1 ∩ Zd)]
  have lu0F : ∫ x in Icc (0:ℝ) 1, |u0F σ0 x| ≤ mF := by linarith [vpos S1F]
  have mN0 : 0 ≤ mN := by linarith [vpos (σ0 ∩ Za), vpos (σ0 ∩ Zc), vpos (σ1 ∩ Zb), vpos (σ1 ∩ Zd)]
  have mF0 : 0 ≤ mF := by linarith [vpos S0F, vpos S1F]
  ------------------------------------------------------------------ cross terms
  have gN := good_UN h0m h1m; have gF := good_UF h0m h1m; have g0N := good_u0N h0m h1m
  have bound : ∀ X a b A' B' : ℝ, |X| ≤ a * b → 0 ≤ a → a ≤ A' → 0 ≤ b → b ≤ B' → |X| ≤ A' * B' := by
    intro X a b A' B' h ha haA hb hbB
    exact h.trans (mul_le_mul haA hbB hb (ha.trans haA))
  have c1 := bound _ _ _ mN mF (A_abs_le gN gF) (nn _ _) lUN (nn _ _) lUF
  have c2 := bound _ _ _ mF mN (A_abs_le gF gN) (nn _ _) lUF (nn _ _) lUN
  have c3 := bound _ _ _ mN mF (B_abs_le gN g0F) (nn _ _) lUN (nn _ _) lu0F
  have c4 := bound _ _ _ mF mN (B_abs_le gF g0N) (nn _ _) lUF (nn _ _) lu0N
  have c5 := bound _ _ _ mF mF (A_abs_le gF gF) (nn _ _) lUF (nn _ _) lUF
  have c6 := bound _ _ _ mF mF (B_abs_le gF g0F) (nn _ _) lUF (nn _ _) lu0F
  have n1 := neg_abs_le (A (UN σ0 σ1) (UF σ0 σ1))
  have n2 := neg_abs_le (A (UF σ0 σ1) (UN σ0 σ1))
  have n3 := neg_abs_le (B (UN σ0 σ1) (u0F σ0))
  have n4 := neg_abs_le (B (UF σ0 σ1) (u0N σ0))
  have n5 := neg_abs_le (A (UF σ0 σ1) (UF σ0 σ1))
  have n6 := neg_abs_le (B (UF σ0 σ1) (u0F σ0))
  ------------------------------------------------------------------ the near quadratic term
  rw [A_UN_UN h0m h1m, B_UN_u0N h0m h1m, hUa, hUb, hUc, sp0, sp1]
  have key := alg_q (volume.real SaL) (volume.real SaR) (volume.real ScL) (volume.real ScR)
    (volume.real SbL) (volume.real SbR) (vpos _) (vpos _) (vpos _) (vpos _) (vpos _) (vpos _)
  have htot : mN + mF ≤ 20/693 := by
    have : mN + mF = volume.real σ0 + volume.real σ1 := by
      rw [hmN, hmF, vsp0, vsp1, vZa, vZc, vZb]; ring
    linarith only [this, hsmall]
  have far := alg_far mN mF mN0 mF0 htot
  have c2' : |A (UF σ0 σ1) (UN σ0 σ1)| ≤ mN * mF := by rw [mul_comm]; exact c2
  have c4' : |B (UF σ0 σ1) (u0N σ0)| ≤ mN * mF := by rw [mul_comm]; exact c4
  have hdd := sq_nonneg (volume.real (σ1 ∩ Zd))
  linarith only [bAL, bAR, bCL, bCR, bBL, bBR, bD, bF0, bF1, c1, c2', c3, c4', c5, c6,
    n1, n2, n3, n4, n5, n6, key, far, hdd, hmF]

end L221
