/-
  Far221.LocalValue — the value of F at the optimal colouring: F(g*) = 1/154,
  and the local lemma in its final form  F(g) ≥ 1/154.
-/
import Far221.LocalMain

open MeasureTheory Set

noncomputable section

namespace L221

lemma piece_lin {k : ℝ → ℝ} {p q : ℝ} (c0 c1 : ℝ) (hpq : p ≤ q)
    (hk : ∀ s ∈ Ioo p q, k s = c0 + c1 * s) :
    ∫ s in p..q, k s = c0 * (q - p) + c1 * (q ^ 2 - p ^ 2) / 2 := by
  rw [intervalIntegral.integral_of_le hpq, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo hk, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hpq]
  have i1 : IntervalIntegrable (fun _ : ℝ => c0) volume p q := intervalIntegrable_const
  have i2 : IntervalIntegrable (fun x : ℝ => c1 * x) volume p q :=
    (continuous_const.mul continuous_id).intervalIntegrable p q
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  ring

/-- the integrand of F at the optimum -/
def kOpt (s : ℝ) : ℝ := Gs s * PhiE (1/2 - s) + 2 * (Gs s * phiE s)

lemma int_kOpt : IntegrableOn kOpt (Icc (0:ℝ) (1/2)) := by
  have cI : IsCompact (Icc (0:ℝ) (1/2)) := isCompact_Icc
  have i1 : IntegrableOn (fun s => Gs s * PhiE (1/2 - s)) (Icc (0:ℝ) (1/2)) :=
    (good_Gs.integrableOn (by simp)).mul_continuousOn
      ((continuous_PhiE.comp (by fun_prop)).continuousOn) cI
  have i2 : IntegrableOn (fun s => Gs s * phiE s) (Icc (0:ℝ) (1/2)) :=
    (good_Gs.integrableOn (by simp)).mul_continuousOn continuous_phiE.continuousOn cI
  exact i1.add (i2.const_mul 2)

lemma ii_kOpt {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) : IntervalIntegrable kOpt volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact int_kOpt.mono_set (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)

lemma Gs_val {s : ℝ} : Gs s = gs0 s + gs1 s := rfl

theorem F_opt : F gs0 gs1 = 1/154 := by
  have eA : A Gs Gs = ∫ s in Icc (0:ℝ) (1/2), Gs s * PhiE (1/2 - s) := by
    rw [A_iter good_Gs good_Gs]
    exact setIntegral_congr_fun measurableSet_Icc (fun s hs => by rw [profile_a s hs])
  have eB : B Gs gs0 = ∫ s in Icc (0:ℝ) (1/2), Gs s * phiE s := by
    rw [B_iter_left good_Gs good_gs0]
    exact setIntegral_congr_fun measurableSet_Icc (fun s hs => by rw [profile_phi s hs])
  have cI : IsCompact (Icc (0:ℝ) (1/2)) := isCompact_Icc
  have i1 : IntegrableOn (fun s => Gs s * PhiE (1/2 - s)) (Icc (0:ℝ) (1/2)) :=
    (good_Gs.integrableOn (by simp)).mul_continuousOn
      ((continuous_PhiE.comp (by fun_prop)).continuousOn) cI
  have i2 : IntegrableOn (fun s => Gs s * phiE s) (Icc (0:ℝ) (1/2)) :=
    (good_Gs.integrableOn (by simp)).mul_continuousOn continuous_phiE.continuousOn cI
  have eJ : A Gs Gs + 2 * B Gs gs0 = ∫ s in (0:ℝ)..(1/2), kOpt s := by
    rw [eA, eB, ← integral_const_mul, ← integral_add i1 (i2.const_mul 2),
      intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
    rfl
  -- split [0,1/2] into 9 pieces
  have s1 := intervalIntegral.integral_add_adjacent_intervals
    (ii_kOpt (a := 0) (b := 1/154) le_rfl (by norm_num) (by norm_num))
    (ii_kOpt (a := 1/154) (b := 1/2) (by norm_num) (by norm_num) (by norm_num))
  have s2 := intervalIntegral.integral_add_adjacent_intervals
    (ii_kOpt (a := 1/154) (b := 4/77) (by norm_num) (by norm_num) (by norm_num))
    (ii_kOpt (a := 4/77) (b := 1/2) (by norm_num) (by norm_num) (by norm_num))
  have s3 := intervalIntegral.integral_add_adjacent_intervals
    (ii_kOpt (a := 4/77) (b := 8/77) (by norm_num) (by norm_num) (by norm_num))
    (ii_kOpt (a := 8/77) (b := 1/2) (by norm_num) (by norm_num) (by norm_num))
  have s4 := intervalIntegral.integral_add_adjacent_intervals
    (ii_kOpt (a := 8/77) (b := 10/77) (by norm_num) (by norm_num) (by norm_num))
    (ii_kOpt (a := 10/77) (b := 1/2) (by norm_num) (by norm_num) (by norm_num))
  have s5 := intervalIntegral.integral_add_adjacent_intervals
    (ii_kOpt (a := 10/77) (b := 19/77) (by norm_num) (by norm_num) (by norm_num))
    (ii_kOpt (a := 19/77) (b := 1/2) (by norm_num) (by norm_num) (by norm_num))
  have s6 := intervalIntegral.integral_add_adjacent_intervals
    (ii_kOpt (a := 19/77) (b := 57/154) (by norm_num) (by norm_num) (by norm_num))
    (ii_kOpt (a := 57/154) (b := 1/2) (by norm_num) (by norm_num) (by norm_num))
  have s7 := intervalIntegral.integral_add_adjacent_intervals
    (ii_kOpt (a := 57/154) (b := 61/154) (by norm_num) (by norm_num) (by norm_num))
    (ii_kOpt (a := 61/154) (b := 1/2) (by norm_num) (by norm_num) (by norm_num))
  have s8 := intervalIntegral.integral_add_adjacent_intervals
    (ii_kOpt (a := 61/154) (b := 38/77) (by norm_num) (by norm_num) (by norm_num))
    (ii_kOpt (a := 38/77) (b := 1/2) (by norm_num) (by norm_num) (by norm_num))
  -- the 9 pieces
  have p1 := piece_lin (k := kOpt) (p := 0) (q := 1/154) (-12/77) (-8) (by norm_num) (fun s hs => by
    unfold kOpt; rw [Gs_val, gs0_neg (Or.inl (by linarith [hs.2])), gs1_neg (by linarith [hs.2]),
      PhiE_4 (by linarith [hs.2]) (by linarith [hs.1]), phiE_1 hs.1.le (by linarith [hs.2])]; ring)
  have p2 := piece_lin (k := kOpt) (p := 1/154) (q := 4/77) (-14/77) (-4) (by norm_num) (fun s hs => by
    unfold kOpt; rw [Gs_val, gs0_neg (Or.inl (by linarith [hs.2])), gs1_neg (by linarith [hs.2]),
      PhiE_3 (by linarith [hs.2]) (by linarith [hs.1]), phiE_1 (by linarith [hs.1]) hs.2.le]; ring)
  have p3 := piece_lin (k := kOpt) (p := 4/77) (q := 8/77) (-78/77) 12 (by norm_num) (fun s hs => by
    unfold kOpt; rw [Gs_val, gs0_neg (Or.inl hs.2), gs1_neg (by linarith [hs.2]),
      PhiE_3 (by linarith [hs.2]) (by linarith [hs.1]), phiE_2 hs.1.le (by linarith [hs.2])]; ring)
  have p4 := piece_lin (k := kOpt) (p := 8/77) (q := 10/77) 0 0 (by norm_num) (fun s hs => by
    unfold kOpt; rw [Gs_val, gs0_pos hs.1.le (by linarith [hs.2]), gs1_neg hs.2]; ring)
  have p5 := piece_lin (k := kOpt) (p := 10/77) (q := 19/77) (78/77) (-12) (by norm_num) (fun s hs => by
    unfold kOpt; rw [Gs_val, gs0_pos (by linarith [hs.1]) (by linarith [hs.2]),
      gs1_pos hs.1.le (by linarith [hs.2]),
      PhiE_3 (by linarith [hs.2]) (by linarith [hs.1]), phiE_2 (by linarith [hs.1]) hs.2.le]; ring)
  have p6 := piece_lin (k := kOpt) (p := 19/77) (q := 57/154) (-226/77) 4 (by norm_num) (fun s hs => by
    unfold kOpt; rw [Gs_val, gs0_pos (by linarith [hs.1]) (by linarith [hs.2]),
      gs1_pos (by linarith [hs.1]) (by linarith [hs.2]),
      PhiE_3 (by linarith [hs.2]) (by linarith [hs.1]), phiE_3 hs.1.le (by linarith [hs.2])]; ring)
  have p7 := piece_lin (k := kOpt) (p := 57/154) (q := 61/154) (-340/77) 8 (by norm_num) (fun s hs => by
    unfold kOpt; rw [Gs_val, gs0_pos (by linarith [hs.1]) (by linarith [hs.2]),
      gs1_pos (by linarith [hs.1]) (by linarith [hs.2]),
      PhiE_2 (by linarith [hs.2]) (by linarith [hs.1]), phiE_3 (by linarith [hs.1]) (by linarith [hs.2])]; ring)
  have p8 := piece_lin (k := kOpt) (p := 61/154) (q := 38/77) (-6) 12 (by norm_num) (fun s hs => by
    unfold kOpt; rw [Gs_val, gs0_pos (by linarith [hs.1]) hs.2.le,
      gs1_pos (by linarith [hs.1]) (by linarith [hs.2]),
      PhiE_1 (by linarith [hs.2]) (by linarith [hs.1]), phiE_3 (by linarith [hs.1]) (by linarith [hs.2])]; ring)
  have p9 := piece_lin (k := kOpt) (p := 38/77) (q := 1/2) 0 0 (by norm_num) (fun s hs => by
    unfold kOpt; rw [Gs_val, gs0_neg (Or.inr hs.1), gs1_pos (by linarith [hs.1]) (by linarith [hs.2])]; ring)
  have hJ : ∫ s in (0:ℝ)..(1/2), kOpt s = -73/154 := by
    rw [← s1, ← s2, ← s3, ← s4, ← s5, ← s6, ← s7, ← s8, p1, p2, p3, p4, p5, p6, p7, p8, p9]
    norm_num
  show 1/8 + 1/4 * (A Gs Gs + 2 * B Gs gs0) = 1/154
  rw [eJ, hJ]; norm_num

/-- **Local lemma, final form**: a colouring that differs from the optimal one on a set of total
measure at most 20/693 has F ≥ 1/154. -/
theorem local_bound {σ0 σ1 : Set ℝ} (h0m : MeasurableSet σ0) (h1m : MeasurableSet σ1)
    (hs0 : σ0 ⊆ Icc 0 1) (hs1 : σ1 ⊆ Icc 0 (1/2))
    (hsmall : volume.real σ0 + volume.real σ1 ≤ 20/693) :
    1/154 ≤ F (g0f σ0) (g1f σ1) := by
  rw [← F_opt]; exact local_lemma h0m h1m hs0 hs1 hsmall

end L221
