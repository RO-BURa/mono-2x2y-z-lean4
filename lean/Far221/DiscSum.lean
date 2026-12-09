/-
  Far221.DiscSum — the discrete sums as sums over pairs of buckets, and their comparison with the
  continuum values (stage 4, part 4).
-/
import Far221.DiscPair

open MeasureTheory Finset

noncomputable section

namespace L221

/-! ## Reindexing [1, 2J] by buckets -/

lemma sum_Icc_buckets (J : ℕ) (φ : ℕ → ℝ) :
    ∑ x ∈ Icc 1 (2 * J), φ x = ∑ i ∈ range J, (φ (2 * i + 1) + φ (2 * i + 2)) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ← ih, show 2 * (J + 1) = (2 * J + 1) + 1 by ring,
      Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    ring

lemma sum_Icc_extend (n : ℕ) (φ : ℕ → ℝ) (h : ∀ x, n < x → φ x = 0) :
    ∑ x ∈ Icc 1 n, φ x = ∑ x ∈ Icc 1 (2 * nb n), φ x := by
  apply Finset.sum_subset (Icc_subset_Icc_right (by unfold nb; omega))
  intro x hx hnx
  simp only [mem_Icc] at hx hnx
  exact h x (by omega)

/-! ## The discrete sums per pair of buckets -/

/-- Σ c(x) c(y) over the four (x, y) of bucket pair (i, j) with 2x + 2y ≤ n -/
def dA (n : ℕ) (col : ℕ → Bool) (i j : ℕ) : ℝ :=
  (if 2 * (2 * i + 1) + 2 * (2 * j + 1) ≤ n then sg (col (2 * i + 1)) * sg (col (2 * j + 1)) else 0)
  + (if 2 * (2 * i + 1) + 2 * (2 * j + 2) ≤ n then sg (col (2 * i + 1)) * sg (col (2 * j + 2)) else 0)
  + ((if 2 * (2 * i + 2) + 2 * (2 * j + 1) ≤ n then sg (col (2 * i + 2)) * sg (col (2 * j + 1)) else 0)
  + (if 2 * (2 * i + 2) + 2 * (2 * j + 2) ≤ n then sg (col (2 * i + 2)) * sg (col (2 * j + 2)) else 0))

/-- Σ c(x) c(z) over x in bucket i and z = 2j + 2 with 2x < z ≤ n -/
def dB (n : ℕ) (col : ℕ → Bool) (i j : ℕ) : ℝ :=
  (if 2 * i + 1 ≤ j ∧ 2 * j + 2 ≤ n then sg (col (2 * i + 1)) * sg (col (2 * j + 2)) else 0)
  + (if 2 * i + 2 ≤ j ∧ 2 * j + 2 ≤ n then sg (col (2 * i + 2)) * sg (col (2 * j + 2)) else 0)

theorem disc_A (n : ℕ) (col : ℕ → Bool) :
    ∑ p ∈ solS n, sg (col p.1) * sg (col p.2) = ∑ i ∈ range (nb n), ∑ j ∈ range (nb n), dA n col i j := by
  unfold solS
  rw [Finset.sum_filter, Finset.sum_product]
  have inner : ∀ x, ∑ y ∈ Icc 1 n, (if 2 * (x, y).1 + 2 * (x, y).2 ≤ n
      then sg (col (x, y).1) * sg (col (x, y).2) else 0)
      = ∑ j ∈ range (nb n), ((if 2 * x + 2 * (2 * j + 1) ≤ n then sg (col x) * sg (col (2 * j + 1)) else 0)
        + (if 2 * x + 2 * (2 * j + 2) ≤ n then sg (col x) * sg (col (2 * j + 2)) else 0)) := by
    intro x
    rw [sum_Icc_extend n _ (fun y hy => by simp only; rw [if_neg (by omega)]), sum_Icc_buckets]
  simp_rw [inner]
  rw [sum_Icc_extend n _ (fun x hx => by
      apply Finset.sum_eq_zero; intro j _; rw [if_neg (by omega), if_neg (by omega), add_zero]),
    sum_Icc_buckets]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by unfold dA; ring)

theorem disc_B (n : ℕ) (col : ℕ → Bool) :
    ∑ p ∈ solS n, sg (col p.1) * sg (col (2 * p.1 + 2 * p.2))
      = ∑ i ∈ range (nb n), ∑ j ∈ range (nb n), dB n col i j := by
  -- reindex (x, y) ↦ (x, x + y − 1), i.e. z = 2x + 2y = 2j + 2
  have h1 : ∑ p ∈ solS n, sg (col p.1) * sg (col (2 * p.1 + 2 * p.2))
      = ∑ q ∈ (Icc 1 n ×ˢ range (nb n)).filter (fun q => q.1 ≤ q.2 ∧ 2 * q.2 + 2 ≤ n),
          sg (col q.1) * sg (col (2 * q.2 + 2)) := by
    apply Finset.sum_nbij' (fun p => (p.1, p.1 + p.2 - 1)) (fun q => (q.1, q.2 + 1 - q.1))
    · intro p hp
      simp only [solS, mem_filter, mem_product, mem_Icc, mem_coe, mem_range] at hp ⊢
      unfold nb; omega
    · intro q hq
      simp only [solS, mem_filter, mem_product, mem_Icc, mem_coe, mem_range] at hq ⊢
      omega
    · intro p hp
      simp only [solS, mem_filter, mem_product, mem_Icc, mem_coe] at hp
      ext <;> simp <;> omega
    · intro q hq
      simp only [mem_filter, mem_product, mem_Icc, mem_coe, mem_range] at hq
      ext <;> simp <;> omega
    · intro p hp
      simp only [solS, mem_filter, mem_product, mem_Icc, mem_coe] at hp
      simp only
      rw [show 2 * (p.1 + p.2 - 1) + 2 = 2 * p.1 + 2 * p.2 by omega]
  rw [h1, Finset.sum_filter, Finset.sum_product]
  rw [sum_Icc_extend n _ (fun x hx => by
      apply Finset.sum_eq_zero; intro j hj
      simp only [mem_range] at hj
      rw [if_neg (by unfold nb at hj; omega)]),
    sum_Icc_buckets]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by unfold dB; rfl)

/-! ## Comparison per pair of buckets -/

lemma abs_sg_mul (a b : Bool) : |sg a * sg b| ≤ 1 := by rw [abs_mul, abs_sg, abs_sg]; norm_num

lemma abs_ite_le {p : Prop} [Decidable p] {x : ℝ} (h : |x| ≤ 1) : |if p then x else 0| ≤ 1 := by
  split_ifs
  · exact h
  · simp

lemma abs_dA (n : ℕ) (col : ℕ → Bool) (i j : ℕ) : |dA n col i j| ≤ 4 := by
  unfold dA
  have a1 := abs_ite_le (p := 2 * (2 * i + 1) + 2 * (2 * j + 1) ≤ n) (abs_sg_mul (col (2*i+1)) (col (2*j+1)))
  have a2 := abs_ite_le (p := 2 * (2 * i + 1) + 2 * (2 * j + 2) ≤ n) (abs_sg_mul (col (2*i+1)) (col (2*j+2)))
  have a3 := abs_ite_le (p := 2 * (2 * i + 2) + 2 * (2 * j + 1) ≤ n) (abs_sg_mul (col (2*i+2)) (col (2*j+1)))
  have a4 := abs_ite_le (p := 2 * (2 * i + 2) + 2 * (2 * j + 2) ≤ n) (abs_sg_mul (col (2*i+2)) (col (2*j+2)))
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
  linarith

lemma abs_dB (n : ℕ) (col : ℕ → Bool) (i j : ℕ) : |dB n col i j| ≤ 2 := by
  unfold dB
  have a1 := abs_ite_le (p := 2 * i + 1 ≤ j ∧ 2 * j + 2 ≤ n) (abs_sg_mul (col (2*i+1)) (col (2*j+2)))
  have a2 := abs_ite_le (p := 2 * i + 2 ≤ j ∧ 2 * j + 2 ≤ n) (abs_sg_mul (col (2*i+2)) (col (2*j+2)))
  refine (abs_add_le _ _).trans ?_
  linarith

lemma abs_Gc (col : ℕ → Bool) (j : ℕ) : |Gc col j| ≤ 2 := by
  unfold Gc
  refine (abs_add_le _ _).trans ?_
  rw [abs_sg, abs_sg]; norm_num

def errA (n : ℕ) (col : ℕ → Bool) (i j : ℕ) : ℝ :=
  (n : ℝ) ^ 2 / 4 * (Gc col i * Gc col j * A (eb n i) (eb n j)) - dA n col i j

def errB (n : ℕ) (col : ℕ → Bool) (i j : ℕ) : ℝ :=
  (n : ℝ) ^ 2 / 4 * (Gc col i * sg (col (2 * j + 2)) * B (eb n i) (eb n j)) - dB n col i j

lemma errA_bd {n : ℕ} (hn : 0 < n) (col : ℕ → Bool) (i j : ℕ) :
    |errA n col i j| ≤ 8 * (if 4 * (i + j) < n ∧ n < 4 * (i + j + 2) then 1 else 0) := by
  have hq := hh_sq hn
  have hn4 : (0:ℝ) ≤ (n : ℝ) ^ 2 / 4 := by positivity
  by_cases hf : 4 * (i + j + 2) ≤ n
  · have : errA n col i j = 0 := by
      unfold errA dA Gc
      rw [A_bk_full hn hf, if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
      have : (n : ℝ) ^ 2 / 4 * ((sg (col (2 * i + 1)) + sg (col (2 * i + 2))) *
          (sg (col (2 * j + 1)) + sg (col (2 * j + 2))) * (hh n * hh n))
          = (sg (col (2 * i + 1)) + sg (col (2 * i + 2))) * (sg (col (2 * j + 1)) + sg (col (2 * j + 2)))
            * ((n : ℝ) ^ 2 / 4 * (hh n * hh n)) := by ring
      rw [this, hq]; ring
    rw [this]; split_ifs <;> norm_num
  by_cases he : n ≤ 4 * (i + j)
  · have : errA n col i j = 0 := by
      unfold errA dA
      rw [A_bk_empty hn he, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      ring
    rw [this]; split_ifs <;> norm_num
  · rw [if_pos (by omega)]
    unfold errA
    have hA := A_bk_le hn i j
    have hGi := abs_Gc col i
    have hGj := abs_Gc col j
    have hd := abs_dA n col i j
    have h1 : |(n : ℝ) ^ 2 / 4 * (Gc col i * Gc col j * A (eb n i) (eb n j))| ≤ 4 := by
      rw [abs_mul, abs_of_nonneg hn4, abs_mul, abs_mul]
      calc (n : ℝ) ^ 2 / 4 * (|Gc col i| * |Gc col j| * |A (eb n i) (eb n j)|)
          ≤ (n : ℝ) ^ 2 / 4 * (2 * 2 * (hh n * hh n)) := by gcongr
        _ = 4 * ((n : ℝ) ^ 2 / 4 * (hh n * hh n)) := by ring
        _ = 4 := by rw [hq]; ring
    calc _ ≤ _ := abs_sub _ _
      _ ≤ 4 + 4 := add_le_add h1 hd
      _ = 8 * 1 := by norm_num

lemma errB_bd {n : ℕ} (hn : 0 < n) (col : ℕ → Bool) (i j : ℕ) :
    |errB n col i j| ≤ 4 * ((if 2 * i ≤ j ∧ j ≤ 2 * i + 1 then 1 else 0) + (if 2 * j + 1 = n then 1 else 0)) := by
  have hq := hh_sq hn
  have hn4 : (0:ℝ) ≤ (n : ℝ) ^ 2 / 4 := by positivity
  have hnn : (0:ℝ) ≤ (if 2 * i ≤ j ∧ j ≤ 2 * i + 1 then 1 else 0) + (if 2 * j + 1 = n then 1 else 0) := by
    apply add_nonneg <;> split_ifs <;> norm_num
  by_cases hf : 2 * i + 2 ≤ j ∧ 2 * j + 2 ≤ n
  · have : errB n col i j = 0 := by
      unfold errB dB Gc
      rw [B_bk_full hn hf.1 hf.2, if_pos ⟨by omega, hf.2⟩, if_pos hf]
      have : (n : ℝ) ^ 2 / 4 * ((sg (col (2 * i + 1)) + sg (col (2 * i + 2))) * sg (col (2 * j + 2))
          * (hh n * hh n))
          = (sg (col (2 * i + 1)) + sg (col (2 * i + 2))) * sg (col (2 * j + 2))
            * ((n : ℝ) ^ 2 / 4 * (hh n * hh n)) := by ring
      rw [this, hq]; ring
    rw [this, abs_zero]; linarith
  by_cases he : j + 1 ≤ 2 * i ∨ n ≤ 2 * j
  · have : errB n col i j = 0 := by
      unfold errB dB
      rw [B_bk_empty hn he, if_neg (by omega), if_neg (by omega)]
      ring
    rw [this, abs_zero]; linarith
  · have hband : (1:ℝ) ≤ (if 2 * i ≤ j ∧ j ≤ 2 * i + 1 then 1 else 0) + (if 2 * j + 1 = n then 1 else 0) := by
      by_cases h1 : 2 * i ≤ j ∧ j ≤ 2 * i + 1
      · rw [if_pos h1]; split_ifs <;> norm_num
      · rw [if_neg h1, if_pos (by omega)]; norm_num
    unfold errB
    have hB := B_bk_le hn i j
    have hGi := abs_Gc col i
    have hv := abs_sg (col (2 * j + 2))
    have hd := abs_dB n col i j
    have h1 : |(n : ℝ) ^ 2 / 4 * (Gc col i * sg (col (2 * j + 2)) * B (eb n i) (eb n j))| ≤ 2 := by
      rw [abs_mul, abs_of_nonneg hn4, abs_mul, abs_mul, hv]
      calc (n : ℝ) ^ 2 / 4 * (|Gc col i| * 1 * |B (eb n i) (eb n j)|)
          ≤ (n : ℝ) ^ 2 / 4 * (2 * 1 * (hh n * hh n)) := by gcongr
        _ = 2 * ((n : ℝ) ^ 2 / 4 * (hh n * hh n)) := by ring
        _ = 2 := by rw [hq]; ring
    calc _ ≤ _ := abs_sub _ _
      _ ≤ 2 + 2 := add_le_add h1 hd
      _ ≤ 4 * _ := by linarith

/-! ## Counting the boundary pairs -/

lemma card_close (s : Finset ℕ) (h : ∀ a ∈ s, ∀ b ∈ s, a < b + 2) : s.card ≤ 2 := by
  by_contra hc
  push_neg at hc
  obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ := Finset.two_lt_card.mp hc
  have := h a ha b hb; have := h b hb a ha; have := h a ha c hc'; have := h c hc' a ha
  have := h b hb c hc'; have := h c hc' b hb
  omega

lemma bandA_count (n i J : ℕ) :
    ∑ j ∈ range J, (if 4 * (i + j) < n ∧ n < 4 * (i + j + 2) then (1:ℝ) else 0) ≤ 2 := by
  rw [Finset.sum_boole]
  have : ((range J).filter (fun j => 4 * (i + j) < n ∧ n < 4 * (i + j + 2))).card ≤ 2 :=
    card_close _ (fun a ha b hb => by simp only [mem_filter] at ha hb; omega)
  exact_mod_cast this

lemma bandB1_count (i J : ℕ) :
    ∑ j ∈ range J, (if 2 * i ≤ j ∧ j ≤ 2 * i + 1 then (1:ℝ) else 0) ≤ 2 := by
  rw [Finset.sum_boole]
  have : ((range J).filter (fun j => 2 * i ≤ j ∧ j ≤ 2 * i + 1)).card ≤ 2 :=
    card_close _ (fun a ha b hb => by simp only [mem_filter] at ha hb; omega)
  exact_mod_cast this

lemma bandB2_count (n J : ℕ) :
    ∑ j ∈ range J, (if 2 * j + 1 = n then (1:ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have : ((range J).filter (fun j => 2 * j + 1 = n)).card ≤ 1 :=
    Finset.card_le_one.mpr (fun a ha b hb => by simp only [mem_filter] at ha hb; omega)
  exact_mod_cast this

theorem errA_total {n : ℕ} (hn : 0 < n) (col : ℕ → Bool) :
    |∑ i ∈ range (nb n), ∑ j ∈ range (nb n), errA n col i j| ≤ 16 * nb n := by
  calc |∑ i ∈ range (nb n), ∑ j ∈ range (nb n), errA n col i j|
      ≤ ∑ i ∈ range (nb n), |∑ j ∈ range (nb n), errA n col i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (nb n), ∑ j ∈ range (nb n), |errA n col i j| :=
        Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i ∈ range (nb n), ∑ j ∈ range (nb n),
          8 * (if 4 * (i + j) < n ∧ n < 4 * (i + j + 2) then (1:ℝ) else 0) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => errA_bd hn col i j))
    _ ≤ ∑ i ∈ range (nb n), (16 : ℝ) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [← Finset.mul_sum]
        linarith [bandA_count n i (nb n)]
    _ = 16 * nb n := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

theorem errB_total {n : ℕ} (hn : 0 < n) (col : ℕ → Bool) :
    |∑ i ∈ range (nb n), ∑ j ∈ range (nb n), errB n col i j| ≤ 12 * nb n := by
  calc |∑ i ∈ range (nb n), ∑ j ∈ range (nb n), errB n col i j|
      ≤ ∑ i ∈ range (nb n), |∑ j ∈ range (nb n), errB n col i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (nb n), ∑ j ∈ range (nb n), |errB n col i j| :=
        Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i ∈ range (nb n), ∑ j ∈ range (nb n),
          4 * ((if 2 * i ≤ j ∧ j ≤ 2 * i + 1 then (1:ℝ) else 0) + (if 2 * j + 1 = n then 1 else 0)) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => errB_bd hn col i j))
    _ ≤ ∑ i ∈ range (nb n), (12 : ℝ) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        linarith [bandB1_count i (nb n), bandB2_count n (nb n)]
    _ = 12 * nb n := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end L221
