/-
  Far221.DiscStep — the step functions of a colouring of [1, n] (stage 4, part 2):
  buckets of width h = 2/n, the colourings g₀ (even numbers) and g₁ (odd numbers), and the values of
  the kernels on pairs of buckets.
-/
import Far221.Disc

open MeasureTheory Set Finset

noncomputable section

namespace L221

/-- bucket width -/
def hh (n : ℕ) : ℝ := 2 / (n : ℝ)

/-- bucket j holds the integers 2j+1 and 2j+2 -/
def bk (n j : ℕ) : Set ℝ := if j = 0 then Icc 0 (hh n) else Ioc (j * hh n) ((j + 1) * hh n)

/-- number of buckets -/
def nb (n : ℕ) : ℕ := (n + 1) / 2

def eb (n j : ℕ) : ℝ → ℝ := (bk n j).indicator (fun _ => 1)

/-- step function of the colour class par (0: odd numbers 2j+1, 1: even numbers 2j+2) -/
def gst (n : ℕ) (col : ℕ → Bool) (par : ℕ) : ℝ → ℝ :=
  fun s => ∑ j ∈ range (nb n), sg (col (2 * j + 1 + par)) * eb n j s

lemma hh_pos {n : ℕ} (hn : 0 < n) : 0 < hh n := by unfold hh; positivity

lemma bk_meas (n j : ℕ) : MeasurableSet (bk n j) := by
  unfold bk; split_ifs
  · exact measurableSet_Icc
  · exact measurableSet_Ioc

lemma bk_sub (n j : ℕ) : bk n j ⊆ Icc (j * hh n) ((j + 1) * hh n) := by
  unfold bk; split_ifs with h
  · subst h; simp
  · exact Ioc_subset_Icc_self

lemma bk_lt {n j : ℕ} (hj : j ≠ 0) {s : ℝ} (hs : s ∈ bk n j) : (j : ℝ) * hh n < s := by
  unfold bk at hs; rw [if_neg hj] at hs; exact hs.1

lemma good_eb (n j : ℕ) : Good (eb n j) := (good_const 1).indicator (bk_meas n j)

lemma eb_nonneg (n j : ℕ) (s : ℝ) : 0 ≤ eb n j s := by
  unfold eb; by_cases h : s ∈ bk n j <;> simp [h]

lemma eb_le_one (n j : ℕ) (s : ℝ) : eb n j s ≤ 1 := by
  unfold eb; by_cases h : s ∈ bk n j <;> simp [h]

/-! ## Partition of [0, J h] into buckets -/

def telB (n : ℕ) (s : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then (Iio (0:ℝ)).indicator (fun _ => (1:ℝ)) s
  else (Iic ((j : ℝ) * hh n)).indicator (fun _ => (1:ℝ)) s

lemma eb_tel {n : ℕ} (hn : 0 < n) (j : ℕ) (s : ℝ) : eb n j s = telB n s (j+1) - telB n s j := by
  have hp := hh_pos hn
  unfold eb telB bk
  rw [if_neg (Nat.succ_ne_zero j)]
  push_cast
  split_ifs with h
  · subst h
    have e := congrFun (indicator_sdiff (show Iio (0:ℝ) ⊆ Iic ((0 + 1) * hh n) from
      fun y (hy : y < 0) => (by nlinarith : y ≤ (0 + 1) * hh n))
      (fun _ => (1:ℝ))) s
    rw [Iic_sdiff_Iio] at e
    simp only [CharP.cast_eq_zero, zero_add, one_mul] at e ⊢
    rw [e]; rfl
  · have hle : (j : ℝ) * hh n ≤ (j + 1) * hh n := by nlinarith
    have e := congrFun (indicator_sdiff (Set.Iic_subset_Iic.mpr hle) (fun _ => (1:ℝ))) s
    rw [Iic_sdiff_Iic] at e
    rw [e]; rfl

lemma eb_sum {n : ℕ} (hn : 0 < n) (s : ℝ) :
    ∑ j ∈ range (nb n), eb n j s = (Icc (0:ℝ) ((nb n : ℝ) * hh n)).indicator (fun _ => 1) s := by
  rw [Finset.sum_congr rfl (fun j _ => eb_tel hn j s), Finset.sum_range_sub]
  unfold telB
  have hJ : nb n ≠ 0 := by unfold nb; omega
  rw [if_neg hJ, if_pos rfl]
  have hle : (0:ℝ) ≤ (nb n : ℝ) * hh n := mul_nonneg (Nat.cast_nonneg _) (hh_pos hn).le
  have e := congrFun (indicator_sdiff (show Iio (0:ℝ) ⊆ Iic ((nb n : ℝ) * hh n) from
    fun y (hy : y < 0) => (by linarith : y ≤ (nb n : ℝ) * hh n))
    (fun _ => (1:ℝ))) s
  rw [Iic_sdiff_Iio] at e
  rw [e]; rfl

lemma nbh_ge_one {n : ℕ} (hn : 0 < n) : (1:ℝ) ≤ (nb n : ℝ) * hh n := by
  unfold nb hh
  have h2 : (n : ℝ) ≤ 2 * (((n + 1) / 2 : ℕ) : ℝ) := by
    have : n ≤ 2 * ((n + 1) / 2) := by omega
    exact_mod_cast this
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  rw [mul_div_assoc', le_div_iff₀ hnR]; linarith

/-- on [0,1] exactly one bucket indicator is 1 -/
lemma eb_unique {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ∃ j0 ∈ range (nb n), eb n j0 s = 1 ∧ ∀ j ∈ range (nb n), j ≠ j0 → eb n j s = 0 := by
  have hsum := eb_sum hn s
  rw [indicator_of_mem (show s ∈ Icc (0:ℝ) ((nb n : ℝ) * hh n) from
    ⟨hs.1, hs.2.trans (nbh_ge_one hn)⟩)] at hsum
  obtain ⟨j0, hj0, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum]; norm_num)
  have h1 : eb n j0 s = 1 := by
    unfold eb at hne ⊢; by_cases h : s ∈ bk n j0 <;> simp_all
  refine ⟨j0, hj0, h1, fun j hj hjne => ?_⟩
  have hrest : ∑ k ∈ (range (nb n)).erase j0, eb n k s = 0 := by
    rw [← Finset.add_sum_erase _ _ hj0, h1] at hsum; linarith
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => eb_nonneg n k s)).mp hrest j
    (Finset.mem_erase.mpr ⟨hjne, hj⟩)
  exact this

lemma gst_pm {n : ℕ} (hn : 0 < n) (col : ℕ → Bool) (par : ℕ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    gst n col par s = 1 ∨ gst n col par s = -1 := by
  obtain ⟨j0, hj0, h1, h0⟩ := eb_unique hn hs
  unfold gst
  rw [Finset.sum_eq_single j0 (fun j hj hne => by rw [h0 j hj hne, mul_zero])
    (fun h => absurd hj0 h), h1, mul_one]
  unfold sg; split_ifs <;> simp

lemma gst_meas (n : ℕ) (col : ℕ → Bool) (par : ℕ) : Measurable (gst n col par) :=
  (Good.fsum (range (nb n)) (fun j => (good_eb n j).const_mul (sg (col (2 * j + 1 + par))))).meas

lemma gst_col {n : ℕ} (hn : 0 < n) (col : ℕ → Bool) : Col (gst n col 1) (gst n col 0) :=
  ⟨gst_meas n col 1, gst_meas n col 0, fun x hx => gst_pm hn col 1 hx, fun x hx => gst_pm hn col 0 hx⟩

end L221
