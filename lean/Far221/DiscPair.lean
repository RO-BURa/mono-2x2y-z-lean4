/-
  Far221.DiscPair — kernel values on pairs of buckets and the decomposition of F of a step function
  (stage 4, part 3).
-/
import Far221.DiscStep

open MeasureTheory Set Finset

noncomputable section

namespace L221

/-! ## Arithmetic with h = 2/n -/

lemma kh_le {n : ℕ} (hn : 0 < n) {x c : ℝ} (h : 2 * x ≤ c * n) : x * hh n ≤ c := by
  unfold hh
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  rw [mul_div_assoc', div_le_iff₀ hnR]; linarith

lemma kh_ge {n : ℕ} (hn : 0 < n) {x c : ℝ} (h : c * n ≤ 2 * x) : c ≤ x * hh n := by
  unfold hh
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  rw [mul_div_assoc', le_div_iff₀ hnR]; linarith

lemma hh_sq {n : ℕ} (hn : 0 < n) : ((n : ℝ) ^ 2 / 4) * (hh n * hh n) = 1 := by
  unfold hh
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp; ring

/-! ## Bucket integrals -/

lemma bk_fin (n j : ℕ) : volume (bk n j) ≠ ⊤ :=
  ((measure_mono (bk_sub n j)).trans_lt measure_Icc_lt_top).ne

lemma vol_bk {n : ℕ} (hn : 0 < n) (j : ℕ) : volume.real (bk n j) = hh n := by
  have hp := hh_pos hn
  unfold bk; split_ifs with h
  · rw [Real.volume_real_Icc_of_le hp.le]; ring
  · rw [Real.volume_real_Ioc_of_le (by nlinarith)]; ring

lemma int_eb {n : ℕ} (hn : 0 < n) {j : ℕ} {W : Set ℝ} (hsub : bk n j ⊆ W) :
    ∫ s in W, eb n j s = hh n := by
  unfold eb
  rw [setIntegral_indicator (bk_meas n j), inter_eq_right.mpr hsub, setIntegral_const, smul_eq_mul,
    mul_one, vol_bk hn]

lemma int_abs_eb_le {n : ℕ} (hn : 0 < n) (j : ℕ) (W : Set ℝ) :
    ∫ s in W, |eb n j s| ≤ hh n := by
  have e : (fun s => |eb n j s|) = eb n j := by ext s; rw [abs_of_nonneg (eb_nonneg n j s)]
  rw [e]
  unfold eb
  rw [setIntegral_indicator (bk_meas n j), setIntegral_const, smul_eq_mul, mul_one, ← vol_bk hn j]
  exact measureReal_mono inter_subset_right (bk_fin n j)

lemma bk_sub_half {n i : ℕ} (hn : 0 < n) (h : 4 * (i + 1) ≤ n) : bk n i ⊆ Icc (0:ℝ) (1/2) := by
  intro s hs
  have hs' := bk_sub n i hs
  refine ⟨le_trans (mul_nonneg (Nat.cast_nonneg _) (hh_pos hn).le) hs'.1, hs'.2.trans ?_⟩
  apply kh_le hn
  have : (4 * (i + 1) : ℝ) ≤ n := by exact_mod_cast h
  push_cast at this ⊢; linarith

lemma bk_sub_one {n j : ℕ} (hn : 0 < n) (h : 2 * (j + 1) ≤ n) : bk n j ⊆ Icc (0:ℝ) 1 := by
  intro s hs
  have hs' := bk_sub n j hs
  refine ⟨le_trans (mul_nonneg (Nat.cast_nonneg _) (hh_pos hn).le) hs'.1, hs'.2.trans ?_⟩
  apply kh_le hn
  have : (2 * (j + 1) : ℝ) ≤ n := by exact_mod_cast h
  push_cast at this ⊢; linarith

lemma eb_out (n j : ℕ) {x : ℝ} (hx : x ∉ bk n j) : eb n j x = 0 := by
  unfold eb; rw [indicator_of_notMem hx]

/-! ## Kernel values on pairs of buckets -/

lemma A_bk_full {n : ℕ} (hn : 0 < n) {i j : ℕ} (h : 4 * (i + j + 2) ≤ n) :
    A (eb n i) (eb n j) = hh n * hh n := by
  have hi := bk_sub_half hn (i := i) (by omega)
  have hj := bk_sub_half hn (i := j) (by omega)
  have hsum : ((i : ℝ) + 1 + (j + 1)) * hh n ≤ 1/2 := by
    apply kh_le hn
    have : (4 * (i + j + 2) : ℝ) ≤ n := by exact_mod_cast h
    push_cast at this ⊢; linarith
  rw [A_block (P := bk n i) (Q := bk n j) (fun x hx => eb_out n i hx) (fun x hx => eb_out n j hx) 1
      (fun s hs t ht => by
        unfold kA; rw [if_pos]
        have := (bk_sub n i hs).2; have := (bk_sub n j ht).2
        push_cast at *; nlinarith),
    int_eb hn hi, int_eb hn hj]
  ring

lemma A_bk_empty {n : ℕ} (hn : 0 < n) {i j : ℕ} (h : n ≤ 4 * (i + j)) :
    A (eb n i) (eb n j) = 0 := by
  have hp := hh_pos hn
  have hsum : (1/2 : ℝ) ≤ ((i : ℝ) + j) * hh n := by
    apply kh_ge hn
    have : (n : ℝ) ≤ 4 * (i + j) := by exact_mod_cast h
    linarith
  rw [A_block (P := bk n i) (Q := bk n j) (fun x hx => eb_out n i hx) (fun x hx => eb_out n j hx) 0
      (fun s hs t ht => ?_)]
  · ring
  unfold kA; rw [if_neg]
  have hs0 := (bk_sub n i hs).1
  have ht0 := (bk_sub n j ht).1
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi
    have hj : j ≠ 0 := by omega
    have := bk_lt hj ht
    push_cast at *; nlinarith
  · have := bk_lt (Nat.pos_iff_ne_zero.mp hi) hs
    push_cast at *; nlinarith

lemma A_bk_le {n : ℕ} (hn : 0 < n) (i j : ℕ) : |A (eb n i) (eb n j)| ≤ hh n * hh n :=
  (A_abs_le (good_eb n i) (good_eb n j)).trans
    (mul_le_mul (int_abs_eb_le hn i _) (int_abs_eb_le hn j _) (integral_nonneg (fun _ => abs_nonneg _))
      (hh_pos hn).le)

lemma B_bk_full {n : ℕ} (hn : 0 < n) {i j : ℕ} (h1 : 2 * i + 2 ≤ j) (h2 : 2 * j + 2 ≤ n) :
    B (eb n i) (eb n j) = hh n * hh n := by
  have hi := bk_sub_half hn (i := i) (by omega)
  have hj := bk_sub_one hn (j := j) (by omega)
  have hj0 : j ≠ 0 := by omega
  have hR : (2 * ((i : ℝ) + 1)) ≤ j := by exact_mod_cast (show 2 * (i + 1) ≤ j by omega)
  rw [B_block (P := bk n i) (Q := bk n j) (fun x hx => eb_out n i hx) (fun x hx => eb_out n j hx) 1
      (fun s hs t ht => by
        unfold kB; rw [if_pos]
        have h1' := (bk_sub n i hs).2
        have h2' := bk_lt hj0 ht
        have hp := hh_pos hn
        push_cast at *; nlinarith),
    int_eb hn hi, int_eb hn hj]
  ring

lemma B_zero_of_right {U V : ℝ → ℝ} (h : ∀ t ∈ Icc (0:ℝ) 1, V t = 0) : B U V = 0 := by
  unfold B SB
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro p hp
  rw [h p.2 (mem_prod.mp hp).2, mul_zero, mul_zero]

lemma B_bk_empty {n : ℕ} (hn : 0 < n) {i j : ℕ} (h : j + 1 ≤ 2 * i ∨ n ≤ 2 * j) :
    B (eb n i) (eb n j) = 0 := by
  have hp := hh_pos hn
  rcases h with h | h
  · rw [B_block (P := bk n i) (Q := bk n j) (fun x hx => eb_out n i hx) (fun x hx => eb_out n j hx) 0
        (fun s hs t ht => ?_)]
    · ring
    unfold kB; rw [if_neg]
    have hi0 : i ≠ 0 := by omega
    have h1' := bk_lt hi0 hs
    have h2' := (bk_sub n j ht).2
    have hR : ((j : ℝ) + 1) ≤ 2 * i := by exact_mod_cast h
    push_cast at *; nlinarith
  · apply B_zero_of_right
    intro t ht
    apply eb_out
    intro htb
    have hj0 : j ≠ 0 := by omega
    have h1' := bk_lt hj0 htb
    have : (1:ℝ) ≤ (j : ℝ) * hh n := by
      apply kh_ge hn
      have : (n : ℝ) ≤ 2 * j := by exact_mod_cast h
      linarith
    linarith [ht.2]

lemma B_bk_le {n : ℕ} (hn : 0 < n) (i j : ℕ) : |B (eb n i) (eb n j)| ≤ hh n * hh n :=
  (B_abs_le (good_eb n i) (good_eb n j)).trans
    (mul_le_mul (int_abs_eb_le hn i _) (int_abs_eb_le hn j _) (integral_nonneg (fun _ => abs_nonneg _))
      (hh_pos hn).le)

/-! ## F of a step function as a double sum over buckets -/

lemma A_smul2 {f g : ℝ → ℝ} (a b : ℝ) :
    A (fun x => a * f x) (fun y => b * g y) = a * b * A f g := by
  unfold A; rw [← integral_const_mul]; congr 1; ext p; ring

lemma B_smul2 {f g : ℝ → ℝ} (a b : ℝ) :
    B (fun x => a * f x) (fun y => b * g y) = a * b * B f g := by
  unfold B; rw [← integral_const_mul]; congr 1; ext p; ring

lemma A_step (n : ℕ) (a b : ℕ → ℝ) :
    A (fun s => ∑ i ∈ range (nb n), a i * eb n i s) (fun t => ∑ j ∈ range (nb n), b j * eb n j t)
      = ∑ i ∈ range (nb n), ∑ j ∈ range (nb n), a i * b j * A (eb n i) (eb n j) := by
  have gf : ∀ (c : ℕ → ℝ) (i : ℕ), Good (fun s => c i * eb n i s) := fun c i => (good_eb n i).const_mul _
  rw [A_sum_left _ (gf a) (Good.fsum _ (gf b))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [A_sum_right _ (gf a i) (gf b)]
  exact Finset.sum_congr rfl (fun j _ => A_smul2 _ _)

lemma B_step (n : ℕ) (a b : ℕ → ℝ) :
    B (fun s => ∑ i ∈ range (nb n), a i * eb n i s) (fun t => ∑ j ∈ range (nb n), b j * eb n j t)
      = ∑ i ∈ range (nb n), ∑ j ∈ range (nb n), a i * b j * B (eb n i) (eb n j) := by
  have gf : ∀ (c : ℕ → ℝ) (i : ℕ), Good (fun s => c i * eb n i s) := fun c i => (good_eb n i).const_mul _
  rw [B_sum_left _ (gf a) (Good.fsum _ (gf b))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [B_sum_right _ (gf a i) (gf b)]
  exact Finset.sum_congr rfl (fun j _ => B_smul2 _ _)

/-- coefficient of bucket j in G = g₀ + g₁ -/
def Gc (col : ℕ → Bool) (j : ℕ) : ℝ := sg (col (2 * j + 1)) + sg (col (2 * j + 2))

theorem F_step (n : ℕ) (col : ℕ → Bool) :
    F (gst n col 1) (gst n col 0)
      = 1/8 + 1/4 * (∑ i ∈ range (nb n), ∑ j ∈ range (nb n), Gc col i * Gc col j * A (eb n i) (eb n j)
        + 2 * ∑ i ∈ range (nb n), ∑ j ∈ range (nb n),
            Gc col i * sg (col (2 * j + 2)) * B (eb n i) (eb n j)) := by
  have hG : (fun x => gst n col 1 x + gst n col 0 x) = fun s => ∑ i ∈ range (nb n), Gc col i * eb n i s := by
    ext s; unfold gst Gc; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring_nf)
  have h0 : gst n col 1 = fun t => ∑ j ∈ range (nb n), sg (col (2 * j + 2)) * eb n j t := by
    ext t; unfold gst; exact Finset.sum_congr rfl (fun j _ => by ring_nf)
  unfold F
  rw [hG, h0, A_step, B_step]

end L221
