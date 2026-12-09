/-
  Far221.LocalBounds — pointwise lower bounds for the first variation h0, h1
  (all are piecewise-linear identities/inequalities, proved interval by interval).
-/
import Far221.LocalExp

open MeasureTheory Set

noncomputable section

namespace L221

/-! ## Values of the step functions -/

lemma gs0_neg {x : ℝ} (h : x < 8/77 ∨ 38/77 < x) : gs0 x = -1 := by
  have : x ∉ Icc (8/77 : ℝ) (38/77) := by
    rintro ⟨h1, h2⟩; rcases h with h | h <;> linarith
  simp [gs0, I, indicator_of_notMem this]

lemma gs0_pos {x : ℝ} (h1 : 8/77 ≤ x) (h2 : x ≤ 38/77) : gs0 x = 1 := by
  have : x ∈ Icc (8/77 : ℝ) (38/77) := ⟨h1, h2⟩
  simp only [gs0, I, indicator_of_mem this]; norm_num

lemma gs1_neg {x : ℝ} (h : x < 10/77) : gs1 x = -1 := by
  have : x ∉ Icc (10/77 : ℝ) 1 := by rintro ⟨h1, _⟩; linarith
  simp [gs1, I, indicator_of_notMem this]

lemma gs1_pos {x : ℝ} (h1 : 10/77 ≤ x) (h2 : x ≤ 1) : gs1 x = 1 := by
  have : x ∈ Icc (10/77 : ℝ) 1 := ⟨h1, h2⟩
  simp only [gs1, I, indicator_of_mem this]; norm_num

/-! ## Pieces of PhiE and phiE -/

lemma PhiE_1 {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 8/77) : PhiE y = -2 * y := by
  unfold PhiE; simp only [max_def, min_def]; split_ifs <;> linarith
lemma PhiE_2 {y : ℝ} (h0 : 8/77 ≤ y) (h1 : y ≤ 10/77) : PhiE y = -16/77 := by
  unfold PhiE; simp only [max_def, min_def]; split_ifs <;> linarith
lemma PhiE_3 {y : ℝ} (h0 : 10/77 ≤ y) (h1 : y ≤ 38/77) : PhiE y = 2 * y - 36/77 := by
  unfold PhiE; simp only [max_def, min_def]; split_ifs <;> linarith
lemma PhiE_4 {y : ℝ} (h0 : 38/77 ≤ y) (h1 : y ≤ 1) : PhiE y = 40/77 := by
  unfold PhiE; simp only [max_def, min_def]; split_ifs <;> linarith

lemma phiE_1 {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 4/77) : phiE s = 2 * s - 17/77 := by
  unfold phiE; simp only [max_def]; split_ifs <;> linarith
lemma phiE_2 {s : ℝ} (h0 : 4/77 ≤ s) (h1 : s ≤ 19/77) : phiE s = -2 * s - 1/77 := by
  unfold phiE; simp only [max_def]; split_ifs <;> linarith
lemma phiE_3 {s : ℝ} (h0 : 19/77 ≤ s) (h1 : s ≤ 1/2) : phiE s = 2 * s - 1 := by
  unfold phiE; simp only [max_def]; split_ifs <;> linarith

lemma psiE_eq {x : ℝ} (h1 : x ≤ 1) : psiE x = PhiE (x/2) := by
  unfold psiE; rw [min_eq_right (by linarith)]

/-! ## h0 on its 12 pieces of [0,1] -/

lemma ind_in {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/2) : (Icc (0:ℝ) (1/2)).indicator hA x = hA x :=
  indicator_of_mem (show x ∈ Icc (0:ℝ) (1/2) from ⟨h0, h1⟩) _
lemma ind_out {x : ℝ} (h1 : 1/2 < x) : (Icc (0:ℝ) (1/2)).indicator hA x = 0 :=
  indicator_of_notMem (fun h => by linarith [h.2]) _

lemma h0_p1 {x : ℝ} (a : 0 ≤ x) (b : x ≤ 1/154) : h0 x = 23/77 + x := by
  unfold h0; rw [gs0_neg (Or.inl (by linarith)), ind_in a (by linarith), psiE_eq (by linarith),
    hA, PhiE_4 (by linarith) (by linarith), phiE_1 a (by linarith), PhiE_1 (by linarith) (by linarith)]; ring
lemma h0_p2 {x : ℝ} (a : 1/154 ≤ x) (b : x ≤ 4/77) : h0 x = 24/77 - x := by
  unfold h0; rw [gs0_neg (Or.inl (by linarith)), ind_in (by linarith) (by linarith), psiE_eq (by linarith),
    hA, PhiE_3 (by linarith) (by linarith), phiE_1 (by linarith) b, PhiE_1 (by linarith) (by linarith)]; ring
lemma h0_p3 {x : ℝ} (a : 4/77 ≤ x) (b : x < 8/77) : h0 x = 40/77 - 5 * x := by
  unfold h0; rw [gs0_neg (Or.inl b), ind_in (by linarith) (by linarith), psiE_eq (by linarith),
    hA, PhiE_3 (by linarith) (by linarith), phiE_2 a (by linarith), PhiE_1 (by linarith) (by linarith)]; ring
lemma h0_p4 {x : ℝ} (a : 8/77 ≤ x) (b : x ≤ 16/77) : h0 x = 5 * x - 40/77 := by
  unfold h0; rw [gs0_pos a (by linarith), ind_in (by linarith) (by linarith), psiE_eq (by linarith),
    hA, PhiE_3 (by linarith) (by linarith), phiE_2 (by linarith) (by linarith), PhiE_1 (by linarith) (by linarith)]; ring
lemma h0_p5 {x : ℝ} (a : 16/77 ≤ x) (b : x ≤ 19/77) : h0 x = 4 * x - 24/77 := by
  unfold h0; rw [gs0_pos (by linarith) (by linarith), ind_in (by linarith) (by linarith), psiE_eq (by linarith),
    hA, PhiE_3 (by linarith) (by linarith), phiE_2 (by linarith) b, PhiE_2 (by linarith) (by linarith)]; ring
lemma h0_p6 {x : ℝ} (a : 19/77 ≤ x) (b : x ≤ 20/77) : h0 x = 52/77 := by
  unfold h0; rw [gs0_pos (by linarith) (by linarith), ind_in (by linarith) (by linarith), psiE_eq (by linarith),
    hA, PhiE_3 (by linarith) (by linarith), phiE_3 a (by linarith), PhiE_2 (by linarith) (by linarith)]; ring
lemma h0_p7 {x : ℝ} (a : 20/77 ≤ x) (b : x ≤ 57/154) : h0 x = 72/77 - x := by
  unfold h0; rw [gs0_pos (by linarith) (by linarith), ind_in (by linarith) (by linarith), psiE_eq (by linarith),
    hA, PhiE_3 (by linarith) (by linarith), phiE_3 (by linarith) (by linarith), PhiE_3 (by linarith) (by linarith)]; ring
lemma h0_p8 {x : ℝ} (a : 57/154 ≤ x) (b : x ≤ 61/154) : h0 x = 129/77 - 3 * x := by
  unfold h0; rw [gs0_pos (by linarith) (by linarith), ind_in (by linarith) (by linarith), psiE_eq (by linarith),
    hA, PhiE_2 (by linarith) (by linarith), phiE_3 (by linarith) (by linarith), PhiE_3 (by linarith) (by linarith)]; ring
lemma h0_p9 {x : ℝ} (a : 61/154 ≤ x) (b : x ≤ 38/77) : h0 x = 190/77 - 5 * x := by
  unfold h0; rw [gs0_pos (by linarith) b, ind_in (by linarith) (by linarith), psiE_eq (by linarith),
    hA, PhiE_1 (by linarith) (by linarith), phiE_3 (by linarith) (by linarith), PhiE_3 (by linarith) (by linarith)]; ring
lemma h0_p10 {x : ℝ} (a : 38/77 < x) (b : x ≤ 1/2) : h0 x = 5 * x - 190/77 := by
  unfold h0; rw [gs0_neg (Or.inr a), ind_in (by linarith) b, psiE_eq (by linarith),
    hA, PhiE_1 (by linarith) (by linarith), phiE_3 (by linarith) b, PhiE_3 (by linarith) (by linarith)]; ring
lemma h0_p11 {x : ℝ} (a : 1/2 < x) (b : x ≤ 76/77) : h0 x = x - 36/77 := by
  unfold h0; rw [gs0_neg (Or.inr (by linarith)), ind_out a, psiE_eq (by linarith),
    PhiE_3 (by linarith) (by linarith)]; ring
lemma h0_p12 {x : ℝ} (a : 76/77 ≤ x) (b : x ≤ 1) : h0 x = 40/77 := by
  unfold h0; rw [gs0_neg (Or.inr (by linarith)), ind_out (by linarith), psiE_eq b,
    PhiE_4 (by linarith) (by linarith)]; ring

/-! ## h1 on its 7 pieces of [0,1/2] -/

lemma h1_p1 {x : ℝ} (a : 0 ≤ x) (b : x ≤ 1/154) : h1 x = 23/77 + 2 * x := by
  unfold h1; rw [gs1_neg (by linarith), hA, PhiE_4 (by linarith) (by linarith), phiE_1 a (by linarith)]; ring
lemma h1_p2 {x : ℝ} (a : 1/154 ≤ x) (b : x ≤ 4/77) : h1 x = 24/77 := by
  unfold h1; rw [gs1_neg (by linarith), hA, PhiE_3 (by linarith) (by linarith), phiE_1 (by linarith) b]; ring
lemma h1_p3 {x : ℝ} (a : 4/77 ≤ x) (b : x < 10/77) : h1 x = 40/77 - 4 * x := by
  unfold h1; rw [gs1_neg b, hA, PhiE_3 (by linarith) (by linarith), phiE_2 a (by linarith)]; ring
lemma h1_p4 {x : ℝ} (a : 10/77 ≤ x) (b : x ≤ 19/77) : h1 x = 4 * x - 40/77 := by
  unfold h1; rw [gs1_pos a (by linarith), hA, PhiE_3 (by linarith) (by linarith), phiE_2 (by linarith) b]; ring
lemma h1_p5 {x : ℝ} (a : 19/77 ≤ x) (b : x ≤ 57/154) : h1 x = 36/77 := by
  unfold h1; rw [gs1_pos (by linarith) (by linarith), hA, PhiE_3 (by linarith) (by linarith),
    phiE_3 a (by linarith)]; ring
lemma h1_p6 {x : ℝ} (a : 57/154 ≤ x) (b : x ≤ 61/154) : h1 x = 93/77 - 2 * x := by
  unfold h1; rw [gs1_pos (by linarith) (by linarith), hA, PhiE_2 (by linarith) (by linarith),
    phiE_3 (by linarith) (by linarith)]; ring
lemma h1_p7 {x : ℝ} (a : 61/154 ≤ x) (b : x ≤ 1/2) : h1 x = 2 - 4 * x := by
  unfold h1; rw [gs1_pos (by linarith) (by linarith), hA, PhiE_1 (by linarith) (by linarith),
    phiE_3 (by linarith) b]; ring

/-! ## The lower bounds used by the local lemma -/

/-- far region, even numbers: outside Za = [16/231, 32/231] and Zc = [104/231, 148/231] -/
lemma h0_far {x : ℝ} (h0x : 0 ≤ x) (h1x : x ≤ 1) (ha : x < 16/231 ∨ 32/231 < x)
    (hc : x < 104/231 ∨ 148/231 < x) : 40/231 ≤ h0 x := by
  rcases le_or_gt x (1/154) with c1 | c1
  · rw [h0_p1 h0x c1]; linarith
  rcases le_or_gt x (4/77) with c2 | c2
  · rw [h0_p2 c1.le c2]; linarith
  rcases lt_or_ge x (8/77) with c3 | c3
  · rw [h0_p3 c2.le c3]; rcases ha with ha | ha <;> linarith
  rcases le_or_gt x (16/77) with c4 | c4
  · rw [h0_p4 c3 c4]; rcases ha with ha | ha <;> linarith
  rcases le_or_gt x (19/77) with c5 | c5
  · rw [h0_p5 c4.le c5]; linarith
  rcases le_or_gt x (20/77) with c6 | c6
  · rw [h0_p6 c5.le c6]; linarith
  rcases le_or_gt x (57/154) with c7 | c7
  · rw [h0_p7 c6.le c7]; linarith
  rcases le_or_gt x (61/154) with c8 | c8
  · rw [h0_p8 c7.le c8]; linarith
  rcases le_or_gt x (38/77) with c9 | c9
  · rw [h0_p9 c8.le c9]; rcases hc with hc | hc <;> linarith
  rcases le_or_gt x (1/2) with c10 | c10
  · rw [h0_p10 c9 c10]; rcases hc with hc | hc <;> linarith
  rcases le_or_gt x (76/77) with c11 | c11
  · rw [h0_p11 c10 c11]; rcases hc with hc | hc <;> linarith
  · rw [h0_p12 c11.le h1x]; linarith

lemma h0_za_left {x : ℝ} (a : 16/231 ≤ x) (b : x < 24/231) : 5 * (24/231 - x) ≤ h0 x := by
  rw [h0_p3 (by linarith) (by linarith)]; linarith
lemma h0_za_right {x : ℝ} (a : 24/231 ≤ x) (b : x ≤ 32/231) : 5 * (x - 24/231) ≤ h0 x := by
  rw [h0_p4 (by linarith) (by linarith)]; linarith
lemma h0_zc_left {x : ℝ} (a : 104/231 ≤ x) (b : x ≤ 114/231) : 5 * (114/231 - x) ≤ h0 x := by
  rw [h0_p9 (by linarith) (by linarith)]; linarith
lemma h0_zc_right {x : ℝ} (a : 114/231 < x) (b : x ≤ 148/231) : 20/17 * (x - 114/231) ≤ h0 x := by
  rcases le_or_gt x (1/2) with c | c
  · rw [h0_p10 (by linarith) c]; linarith
  · rw [h0_p11 c (by linarith)]; linarith

/-- far region, odd numbers: outside Zb = [18/231, 42/231] and Zd = [207/462, 1/2] -/
lemma h1_far {x : ℝ} (h0x : 0 ≤ x) (h1x : x ≤ 1/2) (hb : x < 18/231 ∨ 42/231 < x)
    (hd : x < 207/462) : 40/231 ≤ h1 x := by
  rcases le_or_gt x (1/154) with c1 | c1
  · rw [h1_p1 h0x c1]; linarith
  rcases le_or_gt x (4/77) with c2 | c2
  · rw [h1_p2 c1.le c2]; linarith
  rcases lt_or_ge x (10/77) with c3 | c3
  · rw [h1_p3 c2.le c3]; rcases hb with hb | hb <;> linarith
  rcases le_or_gt x (19/77) with c4 | c4
  · rw [h1_p4 c3 c4]; rcases hb with hb | hb <;> linarith
  rcases le_or_gt x (57/154) with c5 | c5
  · rw [h1_p5 c4.le c5]; linarith
  rcases le_or_gt x (61/154) with c6 | c6
  · rw [h1_p6 c5.le c6]; linarith
  · rw [h1_p7 c6.le h1x]; linarith

lemma h1_zb_left {x : ℝ} (a : 18/231 ≤ x) (b : x < 30/231) : 4 * (30/231 - x) ≤ h1 x := by
  rw [h1_p3 (by linarith) (by linarith)]; linarith
lemma h1_zb_right {x : ℝ} (a : 30/231 ≤ x) (b : x ≤ 42/231) : 4 * (x - 30/231) ≤ h1 x := by
  rw [h1_p4 (by linarith) (by linarith)]; linarith
lemma h1_zd {x : ℝ} (a : 207/462 ≤ x) (b : x ≤ 1/2) : 4 * (1/2 - x) ≤ h1 x := by
  rw [h1_p7 (by linarith) b]; linarith

end L221
