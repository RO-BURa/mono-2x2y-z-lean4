/-
  Far221.DiscMain — the discrete theorem (stage 4, part 5): every 2-colouring of [1, n] has at
  least n²/616 − 7(n+1) monochromatic ordered solutions of 2x + 2y = z.
-/
import Far221.DiscSum

open MeasureTheory Set Finset

noncomputable section

namespace L221

/-! ## The area of the triangle {s + t ≤ 1/2} -/

lemma A_congr {U U' V V' : ℝ → ℝ} (hU : ∀ x ∈ Icc (0:ℝ) (1/2), U x = U' x)
    (hV : ∀ x ∈ Icc (0:ℝ) (1/2), V x = V' x) : A U V = A U' V' := by
  unfold A SA
  refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) (fun p hp => ?_)
  rw [hU p.1 (mem_prod.mp hp).1, hV p.2 (mem_prod.mp hp).2]

lemma A_one_one_tri : A (fun _ => (1:ℝ)) (fun _ => 1) = 1/8 := by
  rw [A_iter (good_const 1) (good_const 1)]
  have hin : ∀ s ∈ Icc (0:ℝ) (1/2), (1:ℝ) * ∫ t in Icc (0:ℝ) (1/2), kA (s, t) * 1 = 1/2 - 1 * s := by
    intro s hs
    simp only [one_mul, mul_one]
    simp_rw [kA_ind s]
    have e : Icc (0:ℝ) (1/2) ∩ Iic (1/2 - s) = Icc 0 (1/2 - s) := by
      ext y; simp only [mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by linarith [hs.1]⟩, h3⟩
    rw [setIntegral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one, e,
      Real.volume_real_Icc_of_le (by linarith [hs.2])]
    ring
  rw [setIntegral_congr_fun measurableSet_Icc hin, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num), int_lin]
  norm_num

lemma sumA_ones {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ range (nb n), ∑ j ∈ range (nb n), A (eb n i) (eb n j) = 1/8 := by
  have h := A_step n (fun _ => 1) (fun _ => 1)
  simp only [one_mul] at h
  rw [← h, ← A_one_one_tri]
  have hone : ∀ x ∈ Icc (0:ℝ) (1/2), ∑ i ∈ range (nb n), eb n i x = 1 := by
    intro x hx
    rw [eb_sum hn, indicator_of_mem]
    exact ⟨hx.1, hx.2.trans (by linarith [nbh_ge_one hn])⟩
  exact A_congr hone hone

/-! ## The exact identity -/

theorem disc_identity {n : ℕ} (hn : 0 < n) (col : ℕ → Bool) :
    (monoPairs n col : ℝ) = (n : ℝ) ^ 2 / 4 * F (gst n col 1) (gst n col 0)
      - ((∑ i ∈ range (nb n), ∑ j ∈ range (nb n), errA n (fun _ => true) i j)
          + ∑ i ∈ range (nb n), ∑ j ∈ range (nb n), errA n col i j) / 4
      - (∑ i ∈ range (nb n), ∑ j ∈ range (nb n), errB n col i j) / 2 := by
  rw [monoPairs_split]
  have h0 : ∑ p ∈ solS n, (1:ℝ)
      = ∑ p ∈ solS n, sg ((fun _ => true) p.1) * sg ((fun _ => true) p.2) := by
    simp [sg]
  rw [h0, disc_A n (fun _ => true), disc_A n col, disc_B n col, F_step]
  have eA : ∀ c : ℕ → Bool, ∑ i ∈ range (nb n), ∑ j ∈ range (nb n), dA n c i j
      = (n : ℝ) ^ 2 / 4 * (∑ i ∈ range (nb n), ∑ j ∈ range (nb n), Gc c i * Gc c j * A (eb n i) (eb n j))
        - ∑ i ∈ range (nb n), ∑ j ∈ range (nb n), errA n c i j := by
    intro c
    unfold errA
    simp only [Finset.sum_sub_distrib, Finset.mul_sum]
    ring
  have eB : ∑ i ∈ range (nb n), ∑ j ∈ range (nb n), dB n col i j
      = (n : ℝ) ^ 2 / 4 * (∑ i ∈ range (nb n), ∑ j ∈ range (nb n),
          Gc col i * sg (col (2 * j + 2)) * B (eb n i) (eb n j))
        - ∑ i ∈ range (nb n), ∑ j ∈ range (nb n), errB n col i j := by
    unfold errB
    simp only [Finset.sum_sub_distrib, Finset.mul_sum]
    ring
  rw [eA, eA, eB]
  have hGt : ∀ i, Gc (fun _ => true) i = 2 := by intro i; simp [Gc, sg]; norm_num
  simp only [hGt]
  have h4 : ∑ i ∈ range (nb n), ∑ j ∈ range (nb n), (2:ℝ) * 2 * A (eb n i) (eb n j)
      = 4 * ∑ i ∈ range (nb n), ∑ j ∈ range (nb n), A (eb n i) (eb n j) := by
    simp only [Finset.mul_sum]; ring_nf
  rw [h4, sumA_ones hn]
  ring

/-! ## The lower bound -/

theorem disc_lower_nb {n : ℕ} (hn : 0 < n) (col : ℕ → Bool) :
    (n : ℝ) ^ 2 / 616 - 14 * nb n ≤ (monoTriples n col : ℝ) := by
  rw [monoTriples_eq, disc_identity hn col]
  have hF := main_theorem (gst_col hn col)
  have e1 := abs_le.mp (errA_total hn (fun _ => true))
  have e2 := abs_le.mp (errA_total hn col)
  have e3 := abs_le.mp (errB_total hn col)
  have hn4 : (0:ℝ) ≤ (n : ℝ) ^ 2 / 4 := by positivity
  have hm := mul_le_mul_of_nonneg_left hF hn4
  nlinarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, hm]

/-- MAIN DISCRETE THEOREM (lower bound): every 2-colouring of {1, …, n} has at least
n²/616 − 7(n+1) monochromatic ordered solutions (x, y, z) of 2x + 2y = z. -/
theorem disc_lower (n : ℕ) (col : ℕ → Bool) :
    (n : ℝ) ^ 2 / 616 - 7 * (n + 1) ≤ (monoTriples n col : ℝ) := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    have : (0:ℝ) ≤ monoTriples 0 col := Nat.cast_nonneg _
    norm_num; linarith
  · have h := disc_lower_nb hn col
    have hnb : (14 * nb n : ℝ) ≤ 7 * (n + 1) := by
      have : 14 * nb n ≤ 7 * (n + 1) := by unfold nb; omega
      exact_mod_cast this
    linarith

end L221
